import Canon.AlgebraicTopology.Orbispace.Basic.InternalHom
import Canon.AlgebraicTopology.Quasicategory.Colimit

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

noncomputable section

namespace SSet

/-- Uniqueness of transposes: an endomorphism `f` of `Map_OS(Y, X)` with
`ev ∘ (id × f) = ev` is the identity.
Catalogue: ht-not-internal-mapping-orbispace-map-os-y-x. -/
theorem Orbispace.InternalHom.eq_id_of_ev {Y X : Orbispace.{u}} (M : Orbispace.InternalHom Y X)
    (f : hoObj M.obj ⟶ hoObj M.obj)
    (hf : M.isLimit.lift (BinaryFan.mk M.prod.fst (M.prod.snd ≫ f)) ≫ M.ev = M.ev) :
    f = 𝟙 _ := by
  have hid : M.isLimit.lift (BinaryFan.mk M.prod.fst (M.prod.snd ≫ 𝟙 (hoObj M.obj))) = 𝟙 _ :=
    BinaryFan.IsLimit.hom_ext M.isLimit
      ((M.isLimit.fac _ ⟨.left⟩).trans (Category.id_comp _).symm)
      ((M.isLimit.fac _ ⟨.right⟩).trans ((Category.comp_id _).trans (Category.id_comp _).symm))
  have h1 : M.isLimit.lift (BinaryFan.mk M.prod.fst (M.prod.snd ≫ 𝟙 (hoObj M.obj))) ≫ M.ev =
      M.ev :=
    (congrArg (· ≫ M.ev) hid).trans (Category.id_comp _)
  exact (M.bijective M.obj M.prod M.isProduct).1 (hf.trans h1.symm)

/-- `Map_OS(*, X) = X`: out of a terminal orbispace `*` (terminal in `h(OS)`, with `* × X = X` an
∞-categorical product), every internal mapping orbispace has `Map_OS(*, X) ≅ X` in `h(OS)`.
Catalogue: ht-not-internal-mapping-orbispace-map-os-y-x. -/
theorem Orbispace.InternalHom.nonempty_iso_of_isTerminal {Y X : Orbispace.{u}}
    (hY : IsTerminal (hoObj Y))
    (hc : IsProductCone (BinaryFan.mk (hY.from (hoObj X)) (𝟙 (hoObj X))))
    (M : Orbispace.InternalHom Y X) : Nonempty (hoObj M.obj ≅ hoObj X) := by
  let i : hoObj M.obj ⟶ M.prod.pt :=
    M.isLimit.lift (BinaryFan.mk (hY.from (hoObj M.obj)) (𝟙 _))
  have hi : i ≫ M.prod.snd = 𝟙 _ := M.isLimit.fac _ ⟨.right⟩
  have hlift : ∀ {P} (a : P ⟶ hoObj Y) (h : P ⟶ hoObj M.obj),
      M.isLimit.lift (BinaryFan.mk a h) = h ≫ i := fun a h =>
    BinaryFan.IsLimit.hom_ext M.isLimit (hY.hom_ext _ _)
      ((M.isLimit.fac _ ⟨.right⟩).trans (by
        erw [Category.assoc, hi, Category.comp_id]; rfl))
  have hsi : M.prod.snd ≫ i = 𝟙 _ := by
    refine (hlift M.prod.fst M.prod.snd).symm.trans ?_
    exact BinaryFan.IsLimit.hom_ext M.isLimit
      ((M.isLimit.fac _ ⟨.left⟩).trans (Category.id_comp _).symm)
      ((M.isLimit.fac _ ⟨.right⟩).trans (Category.id_comp _).symm)
  obtain ⟨f, hf⟩ := (M.bijective X _ hc).2 (𝟙 _)
  have hf' : f ≫ i ≫ M.ev = 𝟙 _ := by
    refine Eq.trans ?_ hf
    show _ = M.isLimit.lift (BinaryFan.mk (hY.from (hoObj X)) (𝟙 _ ≫ f)) ≫ M.ev
    rw [hlift, Category.id_comp, Category.assoc]
  refine ⟨⟨i ≫ M.ev, f, ?_, hf'⟩⟩
  apply (M.bijective M.obj M.prod M.isProduct).1
  dsimp only
  erw [hlift, hlift, Category.comp_id, hsi, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, hf', Category.comp_id, ← Category.assoc, hsi, Category.id_comp]

end SSet
