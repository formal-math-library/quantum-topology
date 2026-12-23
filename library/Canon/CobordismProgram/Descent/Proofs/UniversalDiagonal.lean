import Canon.CobordismProgram.Descent.Proofs.BaseChange
import Canon.Lemmas.CobordismProgram.Bisimplicial.Diagonal

/-!
# Diagonals of degreewise universal equivalences

The diagonal of a degreewise injective map of bisimplicial sets over a bisimplicial base which is
a universal equivalence in each degree is a universal equivalence over the diagonal of the base:
each step of the filtration of the diagonal stays an attaching step after a base change.

## Main results

* `CobordismProgram.Descent.isUniversal_homOfLE_of_attach`: attaching along a universal
  equivalence.
* `CobordismProgram.Descent.isUniversal_diag_map`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet (baseChange.complex baseChange.map)

namespace CobordismProgram.Descent

open HigherCat Bisimplicial

variable {X Y K P D : SSet.{u}}

/-- A bijective map is a universal equivalence. -/
theorem isUniversal_of_bijective (f : X ⟶ Y) (π : Y ⟶ D)
    (h : ∀ l, Function.Bijective (f.app l)) : IsUniversal f π := fun A a ↦ by
  refine isWeakEquivalence_of_bijective _ fun l ↦ ⟨map_injective a f rfl l (h l).1, ?_⟩
  rintro ⟨⟨y, t⟩, hy⟩
  obtain ⟨x, rfl⟩ := (h l).2 y
  exact ⟨⟨(x, t), hy⟩, rfl⟩

/-- The base change of a subcomplex is the subcomplex of the base change lying over it. -/
def subcomplexMap {A : SSet.{u}} (a : A ⟶ D) (π : K ⟶ D) (S : K.Subcomplex) :
    (baseChange.complex a (S.ι ≫ π) : SSet.{u}) ⟶ (S.preimage (toSource a π) : SSet.{u}) :=
  SSet.Subcomplex.lift (baseChange.map a S.ι rfl) (by
    rintro l - ⟨z, rfl⟩
    exact z.1.1.2)

/-- The base change of a subcomplex is the subcomplex of the base change lying over it. -/
theorem isWeakEquivalence_subcomplexMap {A : SSet.{u}} (a : A ⟶ D) (π : K ⟶ D)
    (S : K.Subcomplex) : IsWeakEquivalence (subcomplexMap a π S) :=
  isWeakEquivalence_of_bijective _ fun l ↦
    ⟨fun _ _ e ↦ map_injective a S.ι rfl l Subtype.val_injective (congrArg Subtype.val e),
      fun z ↦ ⟨⟨(⟨z.1.1.1, z.2⟩, z.1.1.2), z.1.2⟩, rfl⟩⟩

/-- Attaching along a universal equivalence includes by a universal equivalence. -/
theorem isUniversal_homOfLE_of_attach (π : K ⟶ D) {A B : K.Subcomplex} (hAB : A ≤ B) (φ : P ⟶ K)
    (hφ : ∀ l (z : P.obj l), φ.app l z ∈ B.obj l)
    (hcover : ∀ l (x : K.obj l), x ∈ B.obj l → x ∈ A.obj l ∨ ∃ z, φ.app l z = x)
    (hinj : ∀ l (z z' : P.obj l), φ.app l z ∉ A.obj l → φ.app l z = φ.app l z' → z = z')
    (h : IsUniversal (A.preimage φ).ι (φ ≫ π)) :
    IsUniversal (SSet.Subcomplex.homOfLE hAB) (B.ι ≫ π) := fun C c ↦ by
  let φ' := baseChange.map c (π := φ ≫ π) (π' := π) φ rfl
  have key := Bisimplicial.isWeakEquivalence_homOfLE_of_attach
    (A := A.preimage (toSource c π)) (B := B.preimage (toSource c π))
    (fun _ _ hz ↦ hAB _ hz) φ' (fun l z ↦ hφ l z.1.1)
    (fun l z hz ↦ (hcover l z.1.1 hz).imp id fun ⟨w, hw⟩ ↦
      ⟨⟨(w, z.1.2), (congrArg (π.app l) hw).trans z.2⟩, Subtype.ext (Prod.ext hw rfl)⟩)
    (fun l z z' hz e ↦ Subtype.ext (Prod.ext
      (hinj l _ _ hz (congrArg (fun w ↦ w.1.1) e)) (congrArg (fun w ↦ w.1.2) e :))) ?_
  · refine (isWeakEquivalence_subcomplexMap c π B).of_comp_right ?_
    exact show IsWeakEquivalence (subcomplexMap c π A ≫ SSet.Subcomplex.homOfLE _) from
      (isWeakEquivalence_subcomplexMap c π A).comp key
  · refine (isWeakEquivalence_subcomplexMap c (φ ≫ π) (A.preimage φ)).of_comp_left ?_
    exact h c

/-- The first member of an increasing sequence of subcomplexes which exhausts a simplicial set
includes into it by a universal equivalence when each member does into the next. -/
theorem isUniversal_ι_of_chain (π : K ⟶ D) (A : ℕ → K.Subcomplex) (hA : ∀ n, A n ≤ A (n + 1))
    (hcov : ∀ l (x : K.obj l), ∃ n, x ∈ (A n).obj l)
    (h : ∀ n, IsUniversal (SSet.Subcomplex.homOfLE (hA n)) ((A (n + 1)).ι ≫ π)) :
    IsUniversal (A 0).ι π := fun C c ↦ by
  have key := Bisimplicial.isWeakEquivalence_ι_of_chain (fun n ↦ (A n).preimage (toSource c π))
    (fun n _ _ hz ↦ hA n _ hz) (fun l z ↦ hcov l z.1.1) fun n ↦ by
      refine (isWeakEquivalence_subcomplexMap c π (A n)).of_comp_left ?_
      exact show IsWeakEquivalence (baseChange.map c (SSet.Subcomplex.homOfLE (hA n)) rfl ≫
          subcomplexMap c π (A (n + 1))) from
        (h n c).comp (isWeakEquivalence_subcomplexMap c π _)
  exact show IsWeakEquivalence (subcomplexMap c π (A 0) ≫ SSet.Subcomplex.ι _) from
    (isWeakEquivalence_subcomplexMap c π (A 0)).comp key

/-- A product of a universal equivalence with a fixed simplicial set is a universal equivalence. -/
theorem IsUniversal.tensor_right {f : X ⟶ Y} {π : Y ⟶ D} (hf : IsUniversal f π) (T : SSet.{u}) :
    IsUniversal (f ▷ T) (π ▷ T) := fun A a ↦ by
  let c : ∀ {V : SSet.{u}} (ρ : V ⟶ D) (ρ' : V ⊗ T ⟶ D ⊗ T) (_ : ρ ▷ T = ρ'),
      (baseChange.complex a ρ' : SSet.{u}) ⟶ baseChange.complex (a ≫ fst D T) ρ :=
    fun ρ ρ' e ↦ SSet.Subcomplex.lift (lift (toSource a ρ' ≫ fst _ _) (toBase a ρ')) (by
      rintro l - ⟨z, rfl⟩
      subst e
      exact congrArg (fun p : (D ⊗ T).obj l ↦ p.1) z.2)
  have hc : ∀ {V : SSet.{u}} (ρ : V ⟶ D) (ρ' : V ⊗ T ⟶ D ⊗ T) (e : ρ ▷ T = ρ'),
      IsWeakEquivalence (c ρ ρ' e) := fun {V} ρ ρ' e ↦ by
    subst e
    refine isWeakEquivalence_of_bijective _ fun l ↦ ⟨?_, fun ⟨⟨x, t⟩, hx⟩ ↦ ?_⟩
    · rintro ⟨⟨⟨x, k⟩, t⟩, h⟩ ⟨⟨⟨x', k'⟩, t'⟩, h'⟩ he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Subtype.val he)
      obtain rfl : k = k' :=
        (congrArg (fun p : (D ⊗ T).obj l ↦ p.2) h).trans
          (congrArg (fun p : (D ⊗ T).obj l ↦ p.2) h').symm
      rfl
    · exact ⟨⟨((x, (a.app l t).2), t), Prod.ext hx rfl⟩, rfl⟩
  refine (hc π (π ▷ T) rfl).of_comp_right ?_
  exact show IsWeakEquivalence
      (c (f ≫ π) (f ▷ T ≫ π ▷ T) (comp_whiskerRight f π T) ≫ baseChange.map (a ≫ fst D T) f rfl)
    from (hc (f ≫ π) (f ▷ T ≫ π ▷ T) (comp_whiskerRight f π T)).comp (hf _)

/-- The union of the preimage of a universal equivalence with a product includes by a universal
equivalence. -/
theorem isUniversal_unionProd_ι {S : X.Subcomplex} {π : X ⟶ D} (hS : IsUniversal S.ι π)
    (T : Y.Subcomplex) : IsUniversal (S.unionProd T).ι (π ▷ Y) := by
  have key : ∀ V : SSet.{u}, IsUniversal (S.preimage (fst X V)).ι (π ▷ V) := fun V ↦ by
    let e : (S : SSet.{u}) ⊗ V ⟶ (S.preimage (fst X V) : SSet.{u}) :=
      SSet.Subcomplex.lift (S.ι ▷ V) (by
        rintro l - ⟨z, rfl⟩
        exact z.1.2)
    refine (isUniversal_of_bijective e _ fun l ↦ ⟨?_, fun z ↦ ⟨(⟨z.1.1, z.2⟩, z.1.2), rfl⟩⟩)
      |>.of_comp_left (hS.tensor_right V)
    rintro ⟨⟨x, hx⟩, v⟩ ⟨⟨x', hx'⟩, v'⟩ he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Subtype.val he)
    rfl
  have hle : S.preimage (fst X Y) ≤ S.unionProd T := fun l z hz ↦
    (SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hz)
  have step : IsUniversal (SSet.Subcomplex.homOfLE hle) ((S.unionProd T).ι ≫ π ▷ Y) := by
    refine isUniversal_homOfLE_of_attach _ hle (X ◁ T.ι)
      (fun l z ↦ (SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl z.2.2))
      (fun l z hz ↦ ((SSet.Subcomplex.mem_unionProd_iff _ _ _).1 hz).symm.imp id fun h ↦
        ⟨(z.1, ⟨z.2, h⟩), rfl⟩)
      (fun l z z' _ e ↦ ?_) ?_
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj (show (z.1, z.2.1) = (z'.1, z'.2.1) from e)
      exact Prod.ext e₁ (Subtype.ext e₂)
    · exact (key (T : SSet.{u})).postcomp (D ◁ T.ι)
  exact step.of_comp_left (key Y)

/-! ### The filtration of the diagonal -/

variable {W Z B : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (α : W ⟶ Z) (π : Z ⟶ B)

/-- The inclusions of the image and of the collapsed simplices are universal equivalences. -/
theorem isUniversal_part_ι [∀ a, Mono (α.app a)] (h : ∀ a, IsUniversal (α.app a) (π.app a)) :
    ∀ n k, k ≤ n → IsUniversal (part α n k).ι (π.app (op ⦋n⦌)) := by
  have hzero : ∀ n, IsUniversal (part α n 0).ι (π.app (op ⦋n⦌)) := fun n ↦ by
    have e : part α n 0 = SSet.Subcomplex.range (α.app (op ⦋n⦌)) := by
      ext l y
      exact ⟨fun hy ↦ hy.resolve_right fun ⟨_, _, _, _, hi, _⟩ ↦ Nat.not_lt_zero _ hi, Or.inl⟩
    rw [e]
    refine (isUniversal_of_bijective (SSet.Subcomplex.toRange (α.app (op ⦋n⦌))) _ fun l ↦
      (isIso_iff_bijective _).1 inferInstance).of_comp_left ?_
    rw [SSet.Subcomplex.toRange_ι]
    exact h _
  intro n
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := Nat.le_zero.1 hk
    exact hzero 0
  | succ n ih =>
    intro k
    induction k with
    | zero => exact fun _ ↦ hzero _
    | succ k ihk =>
      intro hk
      let i : Fin (n + 1) := ⟨k, hk⟩
      let s : ⦋n + 1⦌ ⟶ ⦋n⦌ := SimplexCategory.σ i
      let δ : ⦋n⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.δ i.succ
      have hret : ∀ {l} (y : (Z.obj (op ⦋n⦌)).obj l), act Z δ (act Z s y) = y := fun y ↦ by
        rw [← act_comp, show δ ≫ s = 𝟙 _ from SimplexCategory.δ_comp_σ_succ, act_id]
      have hpre : (part α (n + 1) k).preimage (Z.map s.op) = part α n k := by
        ext l y
        constructor
        · rintro (hy | ⟨j, m, g, x, hj, hg, hx⟩)
          · refine Or.inl ?_
            rw [← hret y]
            exact mem_range_act α δ hy
          · refine Or.inr ⟨⟨j, by omega⟩, m, δ ≫ g, x, hj, ?_, ?_⟩
            · change g.toOrderHom (i.succ.succAbove _) = g.toOrderHom (i.succ.succAbove _)
              rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, i]; omega),
                Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, i]; omega)]
              convert hg using 2 <;> exact congrArg _ (Fin.ext rfl)
            · rw [act_comp, hx]
              exact hret y
        · rintro (hy | ⟨j, m, g, x, hj, hg, hx⟩)
          · exact Or.inl (mem_range_act α s hy)
          · refine Or.inr ⟨j.castSucc, m, s ≫ g, x, hj, ?_, ?_⟩
            · change g.toOrderHom (i.predAbove _) = g.toOrderHom (i.predAbove _)
              rw [Fin.predAbove_of_le_castSucc _ _ (by simp [Fin.le_def, i]; omega),
                Fin.predAbove_of_le_castSucc _ _ (by simp [Fin.le_def, i]; omega)]
              convert hg using 2 <;> exact Fin.ext rfl
            · rw [act_comp, hx]
      have hle : part α (n + 1) k ≤ part α (n + 1) (k + 1) := fun l y hy ↦
        hy.imp id fun ⟨j, m, g, x, hj, hg, hx⟩ ↦ ⟨j, m, g, x, hj.trans k.lt_succ_self, hg, hx⟩
      have step : IsUniversal (SSet.Subcomplex.homOfLE hle)
          ((part α (n + 1) (k + 1)).ι ≫ π.app (op ⦋n + 1⦌)) := by
        refine isUniversal_homOfLE_of_attach _ hle (Z.map s.op)
          (fun l y ↦ Or.inr ⟨i, n, s, y, Nat.lt_succ_self k,
            (Fin.predAbove_castSucc_self i).trans (Fin.predAbove_succ_self i).symm, rfl⟩) ?_
          (fun l y y' _ e ↦ by rw [← hret y, ← hret y']; exact congrArg (act Z δ) e) ?_
        · rintro l z (hz | ⟨j, m, g, x, hj, hg, hx⟩)
          · exact Or.inl (Or.inl hz)
          · rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hj' | hj'
            · exact Or.inl (Or.inr ⟨j, m, g, x, hj', hg, hx⟩)
            · obtain rfl : j = i := Fin.ext hj'
              obtain ⟨g', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective' g i hg
              exact Or.inr ⟨act Z g' x, by rw [← hx, act_comp]⟩
        · rw [hpre, π.naturality]
          exact (ih k (Nat.lt_succ_iff.1 hk)).postcomp _
      exact step.of_comp_left (ihk (Nat.le_of_succ_le hk))

/-- **The diagonal of a degreewise injective universal equivalence** of bisimplicial sets is a
universal equivalence. -/
theorem isUniversal_diag_map [∀ a, Mono (α.app a)]
    (h : ∀ a, IsUniversal (α.app a) (π.app a)) : IsUniversal (diag.map α) (diag.map π) := by
  have hle : ∀ n, skel α n ≤ skel α (n + 1) := fun n l z hz ↦
    hz.imp id fun ⟨m, hm, h'⟩ ↦ ⟨m, hm.trans n.lt_succ_self, h'⟩
  have hskel : IsUniversal (skel α 0).ι (diag.map π) := by
    refine isUniversal_ι_of_chain _ (skel α) hle (fun l z ↦ ⟨l.unop.len + 1,
      Or.inr ⟨l.unop.len, Nat.lt_succ_self _, 𝟙 _, z, act_id Z _⟩⟩) fun n ↦ ?_
    refine isUniversal_homOfLE_of_attach _ (hle n) (cellMap Z n)
      (fun l z ↦ Or.inr ⟨n, n.lt_succ_self, _, z.1, rfl⟩) ?_ ?_ ?_
    · rintro l z (hz | ⟨m, hm, θ, y, rfl⟩)
      · exact Or.inl (Or.inl hz)
      · rcases (Nat.lt_succ_iff.1 hm).lt_or_eq with hm' | rfl
        · exact Or.inl (Or.inr ⟨m, hm', θ, y, rfl⟩)
        · exact Or.inr ⟨(y, SSet.stdSimplex.objEquiv.{u}.symm θ),
            congrArg (act Z · y) (SSet.stdSimplex.objEquiv.{u}.apply_symm_apply θ)⟩
    · intro l z z' hz e
      obtain ⟨⟨a⟩, rfl⟩ : ∃ j : SimplexCategory, l = op j := ⟨l.unop, rfl⟩
      have hz' : z ∉ ((part α n n).unionProd ∂Δ[n]).obj _ := by
        rw [← preimage_cellMap]
        exact hz
      have hz'' := (SSet.Subcomplex.mem_unionProd_iff _ _ _).not.1 hz'
      obtain ⟨h₁, h₂⟩ := eq_of_act_eq α (of_not_not (not_or.1 hz'').1) (not_or.1 hz'').2 e
      exact Prod.ext h₁ (SSet.stdSimplex.objEquiv.injective h₂)
    · have hnat : cellMap Z n ≫ diag.map π = π.app (op ⦋n⦌) ▷ Δ[n] ≫ cellMap B n := by
        ext l z
        exact ConcreteCategory.congr_hom (NatTrans.congr_app
          (π.naturality (SSet.stdSimplex.objEquiv z.2).op) l) z.1
      rw [preimage_cellMap, hnat]
      exact (isUniversal_unionProd_ι (isUniversal_part_ι α π h n n le_rfl) _).postcomp _
  have e : skel α 0 = SSet.Subcomplex.range (diag.map α) := by
    ext l z
    exact ⟨fun hz ↦ hz.resolve_right fun ⟨_, hm, _⟩ ↦ Nat.not_lt_zero _ hm, Or.inl⟩
  rw [e] at hskel
  have : ∀ l, Mono ((diag.map α).app l) := fun l ↦ (inferInstanceAs (Mono ((α.app l).app l)))
  have : Mono (diag.map α) := NatTrans.mono_of_mono_app _
  rw [← SSet.Subcomplex.toRange_ι (diag.map α)]
  exact (isUniversal_of_bijective _ _ fun l ↦ (isIso_iff_bijective _).1 inferInstance).comp hskel

end CobordismProgram.Descent
