/-
Chains of algebra colours and the module colour from the arrow of the module colour to the empty
family.
-/
import Canon.Lemmas.InfinityCat.KanExtension.ReflectivePairing
import Canon.Lemmas.InfinityCat.KanExtension.JoinChains
import Canon.Lemmas.InfinityCat.NerveSubcomplex
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Actions.BaseExtension

/-!
# The chains of algebra colours and one arrow out of the module colour

The forgetting of the module colours reflects every family into the algebra colours, and the
module colour into the empty family.  So the chains of algebra colours and the module colour are
an inner anodyne extension of the chains of algebra colours together with the arrow from the
module colour to the empty family.

See more: Lurie, *Higher algebra*, Remark 4.2.1.20 and Lemma 3.1.3.4.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.NonAbsorbing.pairMap`, `NonAbsorbing.algebraOrPair`.
* `NonAbsorbing.innerAnodyneExtensions_algebraOrPair`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat InfinityCat.Reflective ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple.NonAbsorbing

open SplitFamily

/-- Forgetting the module colours reflects every family into those of algebra colours. -/
theorem hasReflections_isAlgebra : HasReflections (IsAlgebra : NonAbsorbing.{u} → Prop) :=
  fun X _ => ⟨dropObj X, toDrop X, isAlgebra_dropObj X, fun {_} hY g => existsUnique_toDrop hY g⟩

/-- A family without points is the empty family. -/
theorem eq_empty_of_card {X : NonAbsorbing.{u}} (h : X.obj.obj.points.1 = 0) : X = empty := by
  obtain ⟨⟨⟨k, ⟨n, S⟩, idx⟩, hb⟩⟩ := X
  obtain rfl : n = 0 := h
  obtain rfl : k = 0 := by simpa using (Fintype.card_of_bijective hb).symm
  obtain rfl : S = (∅ : Set (Fin 0)) := Set.eq_empty_of_forall_notMem fun i => i.elim0
  obtain rfl : idx = id := funext fun i => i.elim0
  rfl

/-- A reflection of the module colour into the algebra colours lands in the empty family. -/
theorem eq_empty_of_isReflection {Z : NonAbsorbing.{u}} {f : module ⟶ Z}
    (hf : IsReflection (IsAlgebra : NonAbsorbing.{u} → Prop) f) : Z = empty := by
  obtain ⟨hZ, hnull⟩ := isNull_of_module hf.mem f
  obtain ⟨k, hk, -⟩ := hf.existsUnique isAlgebra_empty (toEmpty module)
  have hid : k ≫ fromEmpty hZ = 𝟙 Z := (hf.existsUnique hf.mem f).unique
    (by rw [← Category.assoc, hk, ← hnull]) (Category.comp_id f)
  refine eq_empty_of_card ?_
  by_contra hne
  have h := congrArg (fun φ : Z ⟶ Z => φ.hom.hom.1.1.fibre ⟨0, Nat.pos_of_ne_zero hne⟩) hid
  exact List.cons_ne_nil _ _ (h.symm.trans rfl)

/-- The arrow from the module colour to the empty family, as a map of the interval. -/
def pairMap : Δ[1] ⟶ nerve NonAbsorbing.{u} :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (toEmpty module))

/-- The objects of its two ends. -/
theorem pairMap_obj {d : SimplexCategoryᵒᵖ} (a : (Δ[1] : SSet.{u}).obj d)
    (i : Fin (d.unop.len + 1)) :
    (pairMap.{u}.app d a : ComposableArrows NonAbsorbing.{u} d.unop.len).obj i =
      (ComposableArrows.mk₁ (toEmpty module.{u})).obj (stdSimplex.asOrderHom a i) :=
  rfl

/-- The empty family is not the module colour. -/
theorem empty_ne_module : empty.{u} ≠ module :=
  ne_module isAlgebra_empty

/-- The chains of the module colour and the empty family are those of the arrow between them. -/
theorem mem_range_pairMap_iff {d : SimplexCategoryᵒᵖ} (x : (nerve NonAbsorbing.{u}).obj d) :
    x ∈ (Subcomplex.range pairMap.{u}).obj d ↔
      ∀ i, (x : ComposableArrows NonAbsorbing.{u} d.unop.len).obj i = module ∨
        (x : ComposableArrows NonAbsorbing.{u} d.unop.len).obj i = empty := by
  classical
  constructor
  · rintro ⟨a, rfl⟩ i
    rw [pairMap_obj]
    rcases Fin.exists_fin_two.1 ⟨stdSimplex.asOrderHom a i, rfl⟩ with h | h
    · rw [h]
      exact Or.inl rfl
    · rw [h]
      exact Or.inr rfl
  · intro h
    let x' : ComposableArrows NonAbsorbing.{u} d.unop.len := x
    let f : Fin (d.unop.len + 1) →o Fin 2 :=
      { toFun := fun i => if x'.obj i = module then 0 else 1
        monotone' := fun i j hij => by
          by_cases hi : x'.obj i = module
          · simp [hi]
          · have hi' : x'.obj i = empty := (h i).resolve_left hi
            have hj : x'.obj j ≠ module := fun hj => false_of_hom_module
              (hi' ▸ isAlgebra_empty : IsAlgebra (x'.obj i)) (x'.map (homOfLE hij) ≫ eqToHom hj)
            simp [hi, hj] }
    have hobj : ∀ i, (ComposableArrows.mk₁ (toEmpty module.{u})).obj (f i) = x'.obj i := fun i => by
      by_cases hi : x'.obj i = module
      · rw [show f i = 0 from if_pos hi]
        exact hi.symm
      · rw [show f i = 1 from if_neg hi]
        exact ((h i).resolve_left hi).symm
    have hsub : ∀ {a b : NonAbsorbing.{u}}, a = module ∨ a = empty → b = module ∨ b = empty →
        ∀ g g' : a ⟶ b, g = g' := by
      rintro a b (rfl | rfl) (rfl | rfl) g g'
      · obtain ⟨i, rfl⟩ := exists_eq_toModule g
        obtain ⟨j, rfl⟩ := exists_eq_toModule g'
        rw [Subtype.ext (Subsingleton.elim (α := Fin 1) i.1 j.1)]
      · exact hom_empty_ext g g'
      · exact (false_of_hom_module isAlgebra_empty g).elim
      · exact hom_empty_ext g g'
    refine ⟨stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk f), ?_⟩
    exact CategoryTheory.Functor.ext hobj fun i j g => hsub
      ((h i).imp (hobj i).trans (hobj i).trans) ((h j).imp (hobj j).trans (hobj j).trans) _ _

/-- The map of the interval is a monomorphism. -/
instance mono_pairMap : Mono pairMap.{u} := by
  have : ∀ d, Mono (pairMap.{u}.app d) := fun d => (mono_iff_injective _).2 fun a b h => by
    obtain ⟨⟨k⟩⟩ := d
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    have e := congrArg
      (fun y : (nerve NonAbsorbing.{u}).obj _ => (y : ComposableArrows _ k).obj i) h
    simp only [pairMap_obj] at e
    have key : Function.Injective (ComposableArrows.mk₁ (toEmpty module.{u})).obj := by
      intro s t hst
      fin_cases s <;> fin_cases t
      · rfl
      · exact absurd hst.symm empty_ne_module
      · exact absurd hst empty_ne_module
      · rfl
    exact key e
  exact NatTrans.mono_of_mono_app _

/-- The chains of algebra colours and the arrow from the module colour to the empty family. -/
abbrev algebraOrPair : (nerve NonAbsorbing.{u}).Subcomplex :=
  Subcomplex.range (nerveMap algebraInclusion) ⊔ Subcomplex.range pairMap

/-- The chains of algebra colours are the chains of families of them. -/
theorem mem_range_algebraInclusion_iff {d : SimplexCategoryᵒᵖ}
    (x : (nerve NonAbsorbing.{u}).obj d) :
    x ∈ (Subcomplex.range (nerveMap algebraInclusion.{u})).obj d ↔
      ∀ i, IsAlgebra ((x : ComposableArrows NonAbsorbing.{u} d.unop.len).obj i) := by
  refine ⟨fun ⟨y, hy⟩ i => hy ▸ ((y : ComposableArrows Algebras.{u} d.unop.len).obj i).property,
    fun h => ?_⟩
  obtain ⟨y, hy⟩ := InfinityCat.JoinChains.exists_comp_eq algebraInclusion.{u}
    (x : ComposableArrows NonAbsorbing.{u} d.unop.len) fun i => ⟨⟨_, h i⟩, rfl⟩
  exact ⟨y, hy⟩

/-- They are chains of algebra colours and the module colour. -/
theorem algebraOrPair_le : algebraOrPair.{u} ≤ baseChains := by
  refine sup_le range_algebraInclusion_le fun d x hx i => ?_
  rcases (mem_range_pairMap_iff x).1 hx i with h | h
  · exact Or.inr h
  · exact Or.inl (h ▸ isAlgebra_empty)

/-- An object of such a chain that is no family of algebra colours is the module colour. -/
theorem eq_module_of_not_isAlgebra {X : NonAbsorbing.{u}} (h : IsBaseOp (op X))
    (h' : ¬ IsAlgebra X) : X = module :=
  h.resolve_left h'

/-- **Inserting the arrow to the empty family is inner anodyne.** -/
theorem innerAnodyneExtensions_algebraOrPair :
    innerAnodyneExtensions (Subcomplex.homOfLE algebraOrPair_le.{u}) := by
  let hZ := hasReflections_isAlgebra.{u}
  have hnew : ∀ {n : ℕ} (y : ComposableArrows NonAbsorbing.{u} (n + 1)) (b : Fin (n + 1)),
      IsReflected hZ y b → ∀ P : NonAbsorbing.{u} → Prop,
      (∀ j, P (y.obj (b.succ.succAbove j))) →
      ∀ (_ : P (y.obj b.succ)) i, P (y.obj i) := fun {n} y b _ P hP h i => by
    rcases Fin.eq_self_or_eq_succAbove b.succ i with rfl | ⟨j, rfl⟩
    · exact h
    · exact hP j
  have htarget : ∀ {n : ℕ} (y : ComposableArrows NonAbsorbing.{u} (n + 1)) (b : Fin (n + 1)),
      IsReflected hZ y b → IsAlgebra (y.obj b.succ) ∧
        (y.obj b.castSucc = module → y.obj b.succ = empty) := fun y b ⟨hb, e⟩ => by
    have hobj : y.obj b.succ = _ := congrArg Comma.right e
    refine ⟨hobj ▸ (hZ.isReflection _ hb.1).mem, fun hm => hobj.trans ?_⟩
    have key : ∀ {X : NonAbsorbing.{u}} (h : ¬ IsAlgebra X), X = module →
        (hZ X h).choose = empty := by
      rintro X h rfl
      exact eq_empty_of_isReflection (hZ.isReflection _ h)
    exact key hb.1 hm
  have hR : IsReflectClosed hZ algebraOrPair.{u} baseChains :=
    { le := algebraOrPair_le
      mem_of_forall := fun x _ h => Or.inl ((mem_range_algebraInclusion_iff (d := op ⦋_⦌) x).2 h)
      mem_of_last := fun {n} x hx hlast => Or.inr ((mem_range_pairMap_iff (d := op ⦋n⦌) x).2 fun i => Or.inl (by
        have hm := eq_module_of_not_isAlgebra (hx (Fin.last n)) hlast
        by_contra hi
        exact false_of_hom_module ((hx i).resolve_right hi)
          (x.map (homOfLE (Fin.le_last i)) ≫ eqToHom hm)))
      mem_ambient_of_face := fun y b hy hf => hnew y b hy (fun X => IsBaseOp (op X)) hf
        (Or.inl (htarget y b hy).1)
      mem_of_face := fun {n} y b hy hf => by
        obtain ⟨hb, -⟩ := id hy
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := b.castSucc) (y := b.succ)
          Fin.castSucc_lt_succ.ne
        rcases hf with hf | hf
        · have h := (mem_range_algebraInclusion_iff _).1 hf j
          change IsAlgebra (y.obj (b.succ.succAbove j)) at h
          rw [hj] at h
          exact absurd h hb.1
        · have hf' := (mem_range_pairMap_iff _).1 hf
          refine Or.inr ((mem_range_pairMap_iff _).2
            (hnew y b hy (fun X => X = module ∨ X = empty) hf' (Or.inr ?_)))
          refine (htarget y b hy).2 ?_
          have h : y.obj (b.succ.succAbove j) = module ∨ y.obj (b.succ.succAbove j) = empty := hf' j
          rw [hj] at h
          exact h.resolve_right fun e => hb.1 (e ▸ isAlgebra_empty) }
  let D := baseChains.{u}
  let e : ((Reflective.base algebraOrPair D : (D : SSet.{u}).Subcomplex) : SSet.{u}) ≅
      (algebraOrPair.{u} : SSet.{u}) :=
    { hom := { app := fun d => ↾fun y => ⟨y.1.1, y.2⟩ }
      inv := { app := fun d => ↾fun x => ⟨⟨x.1, algebraOrPair_le d x.2⟩, x.2⟩ } }
  refine (innerAnodyneExtensions.arrow_mk_iso_iff ?_).1 (Reflective.innerAnodyneExtensions_base hR)
  exact Arrow.isoMk e (Iso.refl _) rfl

end FieldTheoryResults.DefectTriple.NonAbsorbing

end
