/-
Tests for the sheaves of Godement's resolution.
-/
import Canon.Lemmas.DeligneWeight.Godement.SheafCohomology
import Canon.FurtherNotions.DeligneWeight.DiscontinuousSections
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for the sheaves of Godement's resolution

* They are flabby sheaves (`isSheaf_godement`, `isFlasque_godement`), and there are maps that make
  them a resolution (`exists_exact_godement`).
* For the constant presheaf the first of them has all functions as its sections
  (`nonempty_godement_constantPresheaf_equiv`).
* On the Sierpiński space their global sections have the dimensions `1, 2, 3, …`
  (`finrank_godement_sierpinski`).
-/

noncomputable section

namespace GodementSanity

open ComparisonTheorems.DeligneWeight CategoryTheory Opposite TopCat.Presheaf TopologicalSpace
open scoped AlgebraicGeometry

variable {X : TopCat.{0}}

/-- **The terms of the resolution are sheaves.** -/
theorem isSheaf_godement (F : RationalPresheaf X) (n : ℕ) :
    TopCat.Presheaf.IsSheaf (godement F (n + 1)) :=
  ComparisonTheorems.DeligneWeight.isSheaf_godement F n

/-- **The terms of the resolution are flabby.** -/
theorem isFlasque_godement (F : RationalPresheaf X) (n : ℕ) : (godement F (n + 1)).IsFlasque :=
  ComparisonTheorems.DeligneWeight.isFlasque_godement F n

/-- **The sheaves are those of a resolution**: with suitable maps the sequence `0 → F → G F → …` is
exact on the stalks. -/
theorem exists_exact_godement (F : RationalPresheaf X) :
    ∃ d : ∀ n, godement F n ⟶ godement F (n + 1),
      (∀ x, Function.Injective ((stalkFunctor (ModuleCat ℚ) x).map (d 0))) ∧
        ∀ n x, Function.Exact ((stalkFunctor (ModuleCat ℚ) x).map (d n))
          ((stalkFunctor (ModuleCat ℚ) x).map (d (n + 1))) := by
  refine ⟨godementCoboundary F, fun x => (injective_iff_map_eq_zero _).2 fun s hs => ?_,
    isStalkExact_godementCoboundary F⟩
  obtain ⟨U, hU, s, rfl⟩ := exists_germ_eq F s
  obtain ⟨V, hVU, hV, h⟩ := exists_restrict_eq_zero hU ((stalkMap_germ _ hU s).symm.trans hs)
  exact congrFun h ⟨x, hV⟩

/-- The germ map of a neighbourhood is bijective if its restrictions to the smaller ones are. -/
theorem bijective_germ (F : RationalPresheaf X) {U : Opens X} {x : X} (hx : x ∈ U)
    (hU : ∀ (V : Opens X) (h : V ≤ U), x ∈ V → Function.Bijective (F.map (homOfLE h).op)) :
    Function.Bijective (F.germ U x hx) := by
  refine ⟨fun s t h => ?_, fun s => ?_⟩
  · obtain ⟨W, hW, i, j, h⟩ := germ_eq F x hx hx s t h
    exact (hU W i.le hW).1 h
  · obtain ⟨V, hV, s, rfl⟩ := exists_germ_eq F s
    obtain ⟨t, ht⟩ := (hU (V ⊓ U) inf_le_right ⟨hV, hx⟩).2 (F.map (homOfLE inf_le_left).op s)
    refine ⟨t, (F.germ_res_apply (homOfLE inf_le_right) x ⟨hV, hx⟩ t).symm.trans ?_⟩
    exact (congrArg _ ht).trans (F.germ_res_apply (homOfLE inf_le_left) x ⟨hV, hx⟩ s)

/-- **The constants**: the sections of the first sheaf of their resolution are all functions. -/
theorem nonempty_godement_constantPresheaf_equiv (U : Opens X) :
    Nonempty ((godement (constantPresheaf X) 1).obj (op U) ≃ₗ[ℚ] (U → ℚ)) :=
  ⟨LinearEquiv.piCongrRight fun x => (LinearEquiv.ofBijective
    ((constantPresheaf X).germ U x.1 x.2).hom (bijective_germ _ x.2 fun _ _ _ =>
      Function.bijective_id)).symm⟩

/-- The germ map of the smallest neighbourhood of a point is bijective. -/
theorem bijective_germ_of_le (F : RationalPresheaf X) {U : Opens X} {x : X} (hx : x ∈ U)
    (hU : ∀ V : Opens X, x ∈ V → U ≤ V) : Function.Bijective (F.germ U x hx) :=
  bijective_germ F hx fun V h hV => by
    obtain rfl := le_antisymm h (hU V hV)
    exact (congrArg (fun f : F.obj (op V) ⟶ F.obj (op V) => Function.Bijective f)
      (F.map_id (op V))).mpr Function.bijective_id

/-- The open point of the Sierpiński space. -/
def openPoint : Opens (TopCat.of Prop) := ⟨{True}, isOpen_singleton_true⟩

/-- The discontinuous sections over the open point of the Sierpiński space. -/
theorem nonempty_discontinuous_openPoint_equiv (F : RationalPresheaf (TopCat.of Prop)) :
    Nonempty ((discontinuous F).obj (op openPoint) ≃ₗ[ℚ] F.obj (op openPoint)) := by
  let p : openPoint := ⟨True, rfl⟩
  let e := LinearEquiv.ofBijective (F.germ openPoint p.1 p.2).hom (bijective_germ_of_le F p.2
    fun V hV x hx => (show x = True from hx) ▸ hV)
  let g := LinearMap.proj (R := ℚ) (φ := fun x : openPoint => F.stalk x.1) p
  refine ⟨LinearEquiv.ofBijective g ⟨fun s t h => funext ?_, fun a => ?_⟩ ≪≫ₗ e.symm⟩
  · rintro ⟨x, hx⟩
    obtain rfl : x = True := hx
    exact h
  · refine ⟨fun x => (show p = x from Subtype.ext x.2.symm) ▸ a, rfl⟩

/-- The global discontinuous sections on the Sierpiński space. -/
theorem nonempty_discontinuous_top_equiv (F : RationalPresheaf (TopCat.of Prop)) :
    Nonempty ((discontinuous F).obj (op ⊤) ≃ₗ[ℚ] F.obj (op ⊤) × F.obj (op openPoint)) := by
  classical
  let p : (⊤ : Opens (TopCat.of Prop)) := ⟨True, trivial⟩
  let q : (⊤ : Opens (TopCat.of Prop)) := ⟨False, trivial⟩
  let e := LinearEquiv.ofBijective (F.germ openPoint p.1 rfl).hom (bijective_germ_of_le F rfl
    fun V hV x hx => (show x = True from hx) ▸ hV)
  let e' := LinearEquiv.ofBijective (F.germ ⊤ q.1 q.2).hom (bijective_germ_of_le F q.2
    fun V hV x _ => (Filter.mem_top.1 (nhds_false ▸ V.isOpen.mem_nhds hV)).ge trivial)
  let g : (∀ x : (⊤ : Opens (TopCat.of Prop)), F.stalk x.1) →ₗ[ℚ] F.stalk q.1 × F.stalk p.1 :=
    (LinearMap.proj q).prod (LinearMap.proj p)
  refine ⟨LinearEquiv.ofBijective g ⟨fun s t h => funext ?_, fun a => ?_⟩ ≪≫ₗ
    e'.symm.prodCongr e.symm⟩
  · rintro ⟨x, hx⟩
    obtain rfl | rfl := Classical.propComplete x
    · exact congrArg Prod.snd h
    · exact congrArg Prod.fst h
  · refine ⟨Function.update (Pi.single q a.1) p a.2, Prod.ext ?_ ?_⟩
    · exact (Function.update_of_ne (fun h => false_ne_true (congrArg Subtype.val h)) _ _).trans
        (Pi.single_eq_same _ _)
    · exact Function.update_self _ _ _

/-- **The Sierpiński space**: the global sections of the sheaves of the resolution of the constants
have the dimensions `1, 2, 3, …`. -/
theorem finrank_godement_sierpinski (n : ℕ) :
    Module.finrank ℚ ((godement (constantPresheaf (TopCat.of Prop)) n).obj (op ⊤)) = n + 1 := by
  let F := godement (constantPresheaf (TopCat.of Prop))
  suffices ∀ n, Module.Finite ℚ ((F n).obj (op ⊤)) ∧ Module.finrank ℚ ((F n).obj (op ⊤)) = n + 1 ∧
      Nonempty ((F n).obj (op openPoint) ≃ₗ[ℚ] ℚ) from (this n).2.1
  intro n
  induction n with
  | zero => exact ⟨Module.Finite.self ℚ, Module.finrank_self ℚ, ⟨LinearEquiv.refl ℚ ℚ⟩⟩
  | succ n ih =>
    obtain ⟨h, hn, ⟨e⟩⟩ := ih
    obtain ⟨f⟩ := nonempty_discontinuous_top_equiv (F n)
    obtain ⟨g⟩ := nonempty_discontinuous_openPoint_equiv (F n)
    let f' := f ≪≫ₗ (LinearEquiv.refl ℚ _).prodCongr e
    exact ⟨Module.Finite.equiv f'.symm, f'.finrank_eq.trans (by
      rw [Module.finrank_prod, hn, Module.finrank_self]), ⟨g ≪≫ₗ e⟩⟩

end GodementSanity

end
