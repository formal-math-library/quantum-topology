import Canon.DGGPR.Proofs.Spanning.Neck.RowColour
import Canon.DGGPR.Proofs.StateSpace.Quotient
import Canon.DGGPR.StateSpace.Proofs.Bound.CouponValue
import Canon.DGGPR.StateSpace.Proofs.Bound.PairBend
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# The bound on invariant forms

Let a row be a rearrangement of a row `l` and of pairs `(G, +), (G, -)` for distinct colours `G`
of which the duals are generators and which are not colours of `l`.  The forms on the coupons
`rowObj row ⟶ 𝟙` that are invariant under automorphisms of these colours span a space of dimension
at most that of `Hom(𝟙, rowObj l ⊗ F^{⊗ n})`, with `n` the number of pairs.

## Main definitions

* `FieldTheoryResults.DGGPR.pairsRow`: a row of pairs of ends.
* `FieldTheoryResults.DGGPR.rowInvariants`: points invariant under automorphisms of some colours.

## Main results

* `FieldTheoryResults.DGGPR.finrank_invariantForms_le`: the bound.
-/

open CategoryTheory MonoidalCategory
open _root_.DGGPR _root_.DGGPR.Spanning Lyubashenko.Contraction
open Canon (endsObjectMapIso endObjectMapIso tensorListMapIso tensorListMapIso_append
  tensorListAppendIso)

noncomputable section

namespace FieldTheoryResults.DGGPR

universe w v u

section Units

variable {k : Type w} [Field k] [Infinite k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C]

/-- Linear maps on the endomorphisms of an object that agree on the automorphisms agree. -/
theorem linearMap_eq_of_eq_on_isos {V : Type*} [AddCommGroup V] [Module k V] {G : C}
    [FiniteDimensional k (G ⟶ G)] (L L' : (G ⟶ G) →ₗ[k] V)
    (h : ∀ a : G ≅ G, L a.hom = L' a.hom) (a : G ⟶ G) : L a = L' a := by
  let T : Module.End k (G ⟶ G) := Linear.rightComp k G a
  obtain ⟨c, hc⟩ := (Module.End.finite_spectrum T).exists_notMem
  have hb : Function.Injective fun f : G ⟶ G => f ≫ (a - c • 𝟙 G) := by
    intro f f' e
    by_contra hne
    refine hc (Module.End.hasEigenvalue_iff_mem_spectrum.1
      (Module.End.hasEigenvalue_of_hasEigenvector (x := f - f')
        (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 ?_, sub_ne_zero.2 hne⟩)))
    show (f - f') ≫ a = c • (f - f')
    have e' : (f - f') ≫ (a - c • 𝟙 G) = 0 := by
      rw [Preadditive.sub_comp]
      exact sub_eq_zero.2 e
    rw [Preadditive.comp_sub, Linear.comp_smul, Category.comp_id] at e'
    exact sub_eq_zero.1 e'
  obtain ⟨g, hg⟩ := LinearMap.surjective_of_injective
    (f := (Linear.rightComp k G (a - c • 𝟙 G) : (G ⟶ G) →ₗ[k] (G ⟶ G))) hb (𝟙 G)
  let b : G ≅ G :=
    ⟨a - c • 𝟙 G, g, hb (by
      show ((a - c • 𝟙 G) ≫ g) ≫ (a - c • 𝟙 G) = 𝟙 G ≫ (a - c • 𝟙 G)
      rw [Category.assoc, show g ≫ (a - c • 𝟙 G) = 𝟙 G from hg, Category.comp_id,
        Category.id_comp]), hg⟩
  have h1 : L (𝟙 G) = L' (𝟙 G) := h (Iso.refl G)
  have h2 : L (a - c • 𝟙 G) = L' (a - c • 𝟙 G) := h b
  rw [map_sub, map_sub, map_smul, map_smul, h1] at h2
  exact sub_left_injective h2

end Units

section Rows

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The row of the pairs `(G, +), (G, -)`. -/
def pairsRow : List C → List (Canon.TangleEnd C)
  | [] => []
  | G :: Gs => (G, true) :: (G, false) :: pairsRow Gs

/-- Rearranged lines have isomorphic objects, naturally in automorphisms of the colours. -/
theorem exists_iso_of_perm [BraidedCategory C] {s t : List (Canon.TangleEnd C)} (h : s.Perm t) :
    ∃ σ : lineObj s ≅ lineObj t, ∀ e : ∀ x : C, x ≅ x,
      (endsObjectMapIso e s).hom ≫ σ.hom = σ.hom ≫ (endsObjectMapIso e t).hom := by
  induction h with
  | nil => exact ⟨Iso.refl _, fun e => by simp⟩
  | @cons a s t _ ih =>
    obtain ⟨σ, hσ⟩ := ih
    refine ⟨whiskerLeftIso _ σ, fun e => ?_⟩
    show ((endObjectMapIso e a).hom ⊗ₘ (endsObjectMapIso e s).hom) ≫ _ ◁ σ.hom =
      _ ◁ σ.hom ≫ ((endObjectMapIso e a).hom ⊗ₘ (endsObjectMapIso e t).hom)
    rw [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hσ,
      Category.comp_id, Category.id_comp]
  | @swap a b s =>
    refine ⟨(α_ _ _ _).symm ≪≫ whiskerRightIso (β_ _ _) _ ≪≫ α_ _ _ _, fun e => ?_⟩
    show ((endObjectMapIso e b).hom ⊗ₘ (endObjectMapIso e a).hom ⊗ₘ (endsObjectMapIso e s).hom) ≫
        (α_ _ _ _).inv ≫ (β_ _ _).hom ▷ _ ≫ (α_ _ _ _).hom =
      ((α_ _ _ _).inv ≫ (β_ _ _).hom ▷ _ ≫ (α_ _ _ _).hom) ≫
        ((endObjectMapIso e a).hom ⊗ₘ (endObjectMapIso e b).hom ⊗ₘ (endsObjectMapIso e s).hom)
    rw [associator_inv_naturality_assoc, Category.assoc, Category.assoc, ← associator_naturality,
      ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, BraidedCategory.braiding_naturality, Category.comp_id,
      Category.id_comp]
  | trans _ _ ih ih' =>
    obtain ⟨σ, hσ⟩ := ih
    obtain ⟨σ', hσ'⟩ := ih'
    exact ⟨σ ≪≫ σ', fun e => by
      rw [Iso.trans_hom, ← Category.assoc, hσ, Category.assoc, hσ', Category.assoc]⟩

variable {k : Type w} [Field k] [Preadditive C] [Linear k C]

/-- The points of the object of a line that are invariant under the automorphisms of the colours
that are trivial outside `𝒢`. -/
def rowInvariants (k : Type w) [Field k] [Linear k C] (𝒢 : Set C)
    (s : List (Canon.TangleEnd C)) : Submodule k (𝟙_ C ⟶ lineObj s) where
  carrier := {x | ∀ e : ∀ c : C, c ≅ c, (∀ c ∉ 𝒢, e c = Iso.refl c) →
    x ≫ (endsObjectMapIso e s).hom = x}
  zero_mem' _ _ := Limits.zero_comp
  add_mem' hx hy e he := by rw [Preadditive.add_comp, hx e he, hy e he]
  smul_mem' a x hx e he := by rw [Linear.smul_comp, hx e he]

/-- Invariant points follow a natural isomorphism of lines. -/
theorem comp_mem_rowInvariants {𝒢 : Set C} {s t : List (Canon.TangleEnd C)}
    {σ : lineObj s ≅ lineObj t} (hσ : ∀ e : ∀ x : C, x ≅ x,
      (endsObjectMapIso e s).hom ≫ σ.hom = σ.hom ≫ (endsObjectMapIso e t).hom)
    {x : 𝟙_ C ⟶ lineObj s} (hx : x ∈ rowInvariants k 𝒢 s) :
    x ≫ σ.hom ∈ rowInvariants k 𝒢 t := fun e he => by
  rw [Category.assoc, ← hσ e, ← Category.assoc, hx e he]

omit [Preadditive C] in
/-- The object of copies of one colour. -/
theorem nonempty_iso_lineObj_replicate (F : C) : ∀ n : ℕ,
    Nonempty (lineObj (List.replicate n ((F, true) : Canon.TangleEnd C)) ≅
      BraidRep.tensorPow F n)
  | 0 => ⟨Iso.refl _⟩
  | n + 1 => (nonempty_iso_lineObj_replicate F n).map fun u => whiskerLeftIso F u

end Rows

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C]

omit [BraidedCategory C] in
/-- An invariant point is invariant under the endomorphisms of the colour of the first pair. -/
theorem mem_pairInvariants_of_mem_rowInvariants (hC : TensorCat.IsFiniteTensorCategory k C)
    {𝒢 : Set C} {G : C} (hG : G ∈ 𝒢) {s : List (Canon.TangleEnd C)} (hs : ∀ a ∈ s, a.1 ≠ G)
    {x : 𝟙_ C ⟶ lineObj ((G, true) :: (G, false) :: s)}
    (hx : x ∈ rowInvariants k 𝒢 ((G, true) :: (G, false) :: s)) :
    (x : 𝟙_ C ⟶ G ⊗ ((Gᘁ : C) ⊗ lineObj s)) ∈ pairInvariants k G (lineObj s) := by
  classical
  have : FiniteDimensional k (G ⟶ G) := by
    obtain ⟨A, hA⟩ := hC.2.abelian
    subst hA
    have := hC.2
    exact TensorCat.IsLocallyFinite.finite_hom (k := k) G G
  let y : 𝟙_ C ⟶ G ⊗ ((Gᘁ : C) ⊗ lineObj s) := x
  intro a
  refine linearMap_eq_of_eq_on_isos (k := k)
    { toFun := fun a => y ≫ a ▷ _
      map_add' := fun a b => by simp
      map_smul' := fun c a => by
        rw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, RingHom.id_apply] }
    { toFun := fun a : G ⟶ G => y ≫ G ◁ ((aᘁ) ▷ lineObj s)
      map_add' := fun a b => by simp [rightAdjointMate_add]
      map_smul' := fun c a => by
        rw [rightAdjointMate_smul k, MonoidalLinear.smul_whiskerRight,
          MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, RingHom.id_apply] }
    (fun a => ?_) a
  show y ≫ a.hom ▷ _ = y ≫ G ◁ ((a.homᘁ) ▷ lineObj s)
  let e : ∀ c : C, c ≅ c := Function.update (fun c => Iso.refl c) G a
  have heG : e G = a := Function.update_self ..
  have he : ∀ c, c ≠ G → e c = Iso.refl c := fun c hc => Function.update_of_ne hc ..
  have hinv : y ≫ (a.hom ⊗ₘ ((a.invᘁ) ⊗ₘ 𝟙 (lineObj s))) = y := by
    refine Eq.trans ?_ (hx e fun c hc => he c fun h => hc (h ▸ hG))
    refine congrArg (y ≫ ·) ?_
    show _ = ((e G).hom ⊗ₘ (((e G).inv)ᘁ ⊗ₘ (endsObjectMapIso e s).hom))
    rw [heG, endsObjectMapIso_hom_eq_id fun b hb => he _ (hs b hb)]
  conv_rhs => rw [← hinv]
  rw [Category.assoc, ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id,
    ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, ← comp_rightAdjointMate,
    a.hom_inv_id, rightAdjointMate_id, id_tensorHom_id]

variable {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {w : F ⊗ F ⟶ 𝟙_ C}

/-- The invariant points of pairs followed by a line embed into the points of copies of the coend
followed by the line. -/
theorem finrank_rowInvariants_le (hC : TensorCat.IsFiniteTensorCategory k C)
    (hF : TensorCat.IsDualCoend (𝟭 C) F i) (hw : TensorCat.IsNondegeneratePairing w) :
    ∀ (Gs : List C) (l : List (Canon.TangleEnd C)), Gs.Nodup →
      (∀ G ∈ Gs, IsGenerator (Gᘁ : C)) → (∀ a ∈ l, a.1 ∉ Gs) → F ∉ Gs →
      Module.finrank k (rowInvariants k {c | c ∈ Gs} (pairsRow Gs ++ l)) ≤
        Module.finrank k (𝟙_ C ⟶
          lineObj (List.replicate Gs.length ((F, true) : Canon.TangleEnd C) ++ l))
  | [], l, _, _, _, _ => by
    obtain ⟨A, hA⟩ := hC.2.abelian
    subst hA
    have := hC.2
    have := TensorCat.IsLocallyFinite.finite_hom (k := k) (𝟙_ C) (lineObj (pairsRow [] ++ l))
    exact Submodule.finrank_le _
  | G :: Gs, l, hnd, hgen, hl, hFG => by
    have hf : ∀ X Y : C, Module.Finite k (X ⟶ Y) := fun X Y => by
      obtain ⟨A, hA⟩ := hC.2.abelian
      subst hA
      have := hC.2
      exact TensorCat.IsLocallyFinite.finite_hom (k := k) X Y
    obtain ⟨hG, hnd⟩ := List.nodup_cons.1 hnd
    have hFG' : F ≠ G ∧ F ∉ Gs := by simpa using hFG
    have hmem : ∀ {Gs' : List C} {a}, a ∈ pairsRow Gs' → a.1 ∈ Gs' := fun {Gs'} => by
      induction Gs' with
      | nil => simp [pairsRow]
      | cons G' Gs' ih =>
        intro a ha
        simp only [pairsRow, List.mem_cons] at ha
        rcases ha with rfl | rfl | ha
        · exact List.mem_cons_self
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih ha)
    have hs : ∀ a ∈ pairsRow Gs ++ l, a.1 ≠ G := fun a ha h => by
      rcases List.mem_append.1 ha with ha | ha
      · exact hG (h ▸ hmem ha)
      · exact hl a ha (h ▸ List.mem_cons_self)
    obtain ⟨ν, hνi, hνn⟩ := exists_pairEmbedding (k := k) hC hF hw (hgen G List.mem_cons_self)
    obtain ⟨σ, hσ⟩ := exists_iso_of_perm
      (List.perm_middle (a := ((F, true) : Canon.TangleEnd C)) (l₁ := pairsRow Gs) (l₂ := l)).symm
    let 𝒢 : Set C := {c | c ∈ G :: Gs}
    let pair : rowInvariants k 𝒢 (pairsRow (G :: Gs) ++ l) →ₗ[k]
        pairInvariants k G (lineObj (pairsRow Gs ++ l)) :=
      { toFun := fun x => ⟨x.1,
          mem_pairInvariants_of_mem_rowInvariants hC List.mem_cons_self hs x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hmove : ∀ x, (show 𝟙_ C ⟶ lineObj ((F, true) :: (pairsRow Gs ++ l)) from
        ν _ (pair x)) ∈ rowInvariants k {c | c ∈ Gs} ((F, true) :: (pairsRow Gs ++ l)) := by
      intro x e he
      have hr : ∀ c, c = G ∨ c = F → e c = Iso.refl c := fun c hc => he c (by
        rcases hc with rfl | rfl
        exacts [hG, hFG'.2])
      have hx : (pair x).1 ≫ G ◁ ((Gᘁ : C) ◁ (endsObjectMapIso e (pairsRow Gs ++ l)).hom) =
          (pair x).1 := by
        refine Eq.trans (congrArg (_ ≫ ·) ?_)
          (x.2 e fun c hc => he c fun h => hc (List.mem_cons_of_mem _ h))
        show _ = ((e G).hom ⊗ₘ (((e G).inv)ᘁ ⊗ₘ (endsObjectMapIso e (pairsRow Gs ++ l)).hom))
        rw [hr G (.inl rfl)]
        simp
      refine Eq.trans (congrArg (_ ≫ ·) ?_) ((hνn _ _ _ (pair x) (pair x) hx.symm).symm)
      show ((e F).hom ⊗ₘ (endsObjectMapIso e (pairsRow Gs ++ l)).hom) = _
      rw [hr F (.inr rfl), Iso.refl_hom, id_tensorHom]
    let step : rowInvariants k 𝒢 (pairsRow (G :: Gs) ++ l) →ₗ[k]
        rowInvariants k {c | c ∈ Gs} (pairsRow Gs ++ (F, true) :: l) :=
      LinearMap.codRestrict _
        ((Linear.rightComp k (𝟙_ C) σ.hom).comp ((ν _).comp pair))
        fun x => comp_mem_rowInvariants hσ (hmove x)
    have hstep : Function.Injective step := fun x y h => by
      have h' : ν _ (pair x) ≫ σ.hom = ν _ (pair y) ≫ σ.hom := congrArg Subtype.val h
      have h'' := hνi _ ((cancel_mono σ.hom).1 h')
      exact Subtype.ext (congrArg (fun z : pairInvariants k G _ => z.1) h'')
    have := hf (𝟙_ C) (lineObj (pairsRow Gs ++ (F, true) :: l))
    refine (LinearMap.finrank_le_finrank_of_injective hstep).trans
      ((finrank_rowInvariants_le hC hF hw Gs ((F, true) :: l) hnd
        (fun G' hG' => hgen G' (List.mem_cons_of_mem _ hG')) ?_ hFG'.2).trans (le_of_eq ?_))
    · rintro a (_ | ⟨_, ha⟩)
      exacts [hFG'.2, fun h => hl a ha (List.mem_cons_of_mem _ h)]
    · obtain ⟨τ, -⟩ := exists_iso_of_perm (List.perm_middle (a := ((F, true) : Canon.TangleEnd C))
        (l₁ := List.replicate Gs.length (F, true)) (l₂ := l))
      exact (Linear.homCongr k (Iso.refl (𝟙_ C)) τ).finrank_eq

/-- **The bound on invariant forms.** -/
theorem finrank_invariantForms_le (hC : TensorCat.IsFiniteTensorCategory k C)
    (h1 : Simple (𝟙_ C)) (hu : TensorCat.IsDistinguishedInvertible (𝟙_ C))
    (hF : TensorCat.IsDualCoend (𝟭 C) F i) (hw : TensorCat.IsNondegeneratePairing w)
    {θ : 𝟭 C ≅ 𝟭 C} {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (ht0 : t ≠ 0)
    {Gs : List C} (hnd : Gs.Nodup) (hgen : ∀ G ∈ Gs, IsGenerator (Gᘁ : C))
    {l : List (C × Bool)} (hl : ∀ a ∈ l, a.1 ∉ Gs) (hFG : F ∉ Gs)
    {row : List (C × Bool)} (hperm : List.Perm row (pairsRow Gs ++ l))
    (hP : ∃ a ∈ row, Projective a.1) (K : Submodule k (Module.Dual k (rowObj row ⟶ 𝟙_ C)))
    (hK : ∀ φ ∈ K, ∀ e : ∀ x : C, x ≅ x, (∀ x ∉ Gs, e x = Iso.refl x) →
      ∀ f : rowObj row ⟶ 𝟙_ C, φ ((rowEndsMap e row).inv ≫ f) = φ f) :
    Module.finrank k K ≤
      Module.finrank k (𝟙_ C ⟶ rowObj l ⊗ BraidRep.tensorPow F Gs.length) := by
  have hf : ∀ X Y : C, Module.Finite k (X ⟶ Y) := fun X Y => by
    obtain ⟨A, hA⟩ := hC.2.abelian
    subst hA
    have := hC.2
    exact TensorCat.IsLocallyFinite.finite_hom (k := k) X Y
  let P : (isProjective C).FullSubcategory := ⟨rowObj row, isProjective_rowObj row hP⟩
  have := hf (𝟙_ C) (rowObj row)
  have := hf (rowObj row) (𝟙_ C)
  let Φ : (𝟙_ C ⟶ rowObj row) →ₗ[k] Module.Dual k (rowObj row ⟶ 𝟙_ C) :=
    LinearMap.mk₂ k (fun x f => t P (f ≫ x)) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      (fun _ _ _ => by simp) (fun _ _ _ => by simp)
  let Ψ : (rowObj row ⟶ 𝟙_ C) →ₗ[k] Module.Dual k (𝟙_ C ⟶ rowObj row) :=
    LinearMap.mk₂ k (fun f x => t P (f ≫ x)) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      (fun _ _ _ => by simp) (fun _ _ _ => by simp)
  have hnd' := trace_comp_nondegenerate hC h1 hu ht ht0 P (𝟙_ C)
  have hΦ : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun x hx =>
    hnd'.1 x fun f => LinearMap.congr_fun hx f
  have hΨ : Function.Injective Ψ := (injective_iff_map_eq_zero Ψ).2 fun f hfx =>
    hnd'.2 f fun x => LinearMap.congr_fun hfx x
  have hdim : Module.finrank k (𝟙_ C ⟶ rowObj row) =
      Module.finrank k (Module.Dual k (rowObj row ⟶ 𝟙_ C)) := by
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective hΦ) ?_
    rw [Subspace.dual_finrank_eq, ← Subspace.dual_finrank_eq (V := 𝟙_ C ⟶ rowObj row)]
    exact LinearMap.finrank_le_finrank_of_injective hΨ
  let Φ' := LinearEquiv.ofBijective Φ
    ⟨hΦ, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hΦ⟩
  obtain ⟨σ, hσ⟩ := exists_iso_of_perm hperm
  have hinv : ∀ φ : K, Φ'.symm φ.1 ≫ (rowIso row).hom ∈ rowInvariants k {c | c ∈ Gs} row := by
    rintro ⟨φ, hφ⟩ e he
    set x := Φ'.symm φ
    have hx : Φ x = φ := Φ'.apply_symm_apply φ
    have hxe : x ≫ (rowEndsMap e row).inv = x := hΦ (LinearMap.ext fun f => by
      show t P (f ≫ x ≫ (rowEndsMap e row).inv) = t P (f ≫ x)
      rw [← Category.assoc, ht.2.2.1 P P (f ≫ x) (rowEndsMap e row).inv, ← Category.assoc]
      exact (LinearMap.congr_fun hx _).trans
        ((hK φ hφ e he f).trans (LinearMap.congr_fun hx f).symm))
    have h2 : x ≫ (rowIso row).hom ≫ (endsObjectMapIso e row).inv = x ≫ (rowIso row).hom := by
      conv_rhs => rw [← hxe]
      simp [rowEndsMap]
    rw [← Iso.eq_comp_inv, Category.assoc]
    exact h2.symm
  let emb : K →ₗ[k] rowInvariants k {c | c ∈ Gs} (pairsRow Gs ++ l) :=
    LinearMap.codRestrict _
      ((Linear.rightComp k (𝟙_ C) ((rowIso row).hom ≫ σ.hom)).comp
        (Φ'.symm.toLinearMap.comp K.subtype))
      fun φ => by
        have h := comp_mem_rowInvariants hσ (hinv φ)
        rw [Category.assoc] at h
        exact h
  have hemb : Function.Injective emb := fun φ ψ h => by
    have h' : Φ'.symm φ.1 ≫ (rowIso row).hom ≫ σ.hom = Φ'.symm ψ.1 ≫ (rowIso row).hom ≫ σ.hom :=
      congrArg Subtype.val h
    exact Subtype.ext (Φ'.symm.injective ((cancel_mono _).1 h'))
  have := hf (𝟙_ C) (lineObj (pairsRow Gs ++ l))
  refine (LinearMap.finrank_le_finrank_of_injective hemb).trans
    ((finrank_rowInvariants_le hC hF hw Gs l hnd hgen hl hFG).trans (le_of_eq ?_))
  obtain ⟨τ, -⟩ := exists_iso_of_perm (List.perm_append_comm
    (l₁ := List.replicate Gs.length ((F, true) : Canon.TangleEnd C)) (l₂ := l))
  obtain ⟨u⟩ := nonempty_iso_lineObj_replicate F Gs.length
  exact (Linear.homCongr k (Iso.refl (𝟙_ C))
    (τ ≪≫ tensorListAppendIso _ _ _ ≪≫ ((rowIso l).symm ⊗ᵢ u))).finrank_eq

end FieldTheoryResults.DGGPR
