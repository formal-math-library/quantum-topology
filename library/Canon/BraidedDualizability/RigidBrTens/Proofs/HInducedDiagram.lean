/-
Composites of diagrams of bimodule transformations along an object.
-/
import Canon.BraidedDualizability.RigidBrTens.Proofs.HInducedUnique

/-!
# Diagrams induced on composites along an object

Two diagrams of centred bimodule functors, of the same shape, induce exactly one diagram of centred
bimodule functors, up to isomorphism, between composites of their sources and of their targets along
the middle braided tensor category. So the relative tensor product is a functor of its two factors.

* `BraidedDualizability.exists_isHInducedDiagram_forall_nonempty_iso`: existence and uniqueness.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.13.
-/

open CategoryTheory MonoidalCategory PrTensor

universe u

namespace BraidedDualizability

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal
  CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

variable {k : Type u} [Field k] {A₁ A₂ A₃ : BrTensCat k} {C₁ D₁ : CentralAlg A₁ A₂}
  {C₂ D₂ : CentralAlg A₂ A₃} {CC DD : CentralAlg A₁ A₃} {M M' : CenteredBimod C₁ D₁}
  {N N' : CenteredBimod C₂ D₂} {cC : CentralAlg.Composite C₁ C₂ CC}
  {cD : CentralAlg.Composite D₁ D₂ DD} {Q Q' : CenteredBimod CC DD}

/-- Bimodule transformations out of a composite are equal if their components at the objects
`m ⊠ n` are. -/
theorem hom_ext_hcomposite (c : CenteredBimod.HComposite M N cC cD Q) {H H' : Q ⟶ Q'}
    {θ θ' : H ⟶ H'} (h : ∀ (m : M.carrier) (n : N.carrier),
      θ.1.app ((c.functor.functor.obj m).obj n) = θ'.1.app ((c.functor.functor.obj m).obj n)) :
    θ = θ' :=
  have := Q'.toBimodCatB.isLocallyPresentable
  TensorCat.BimoduleFunctor.hom_ext (c.isRelativeDeligneKellyProduct.natTrans_ext
    (PrTensorLemmas.isCocontinuousLinear_bimodCatHom H.toHom)
    (PrTensorLemmas.isCocontinuousLinear_bimodCatHom H'.toHom) _ _ h)

/-- Two diagrams induced by the same two diagrams are isomorphic. -/
theorem nonempty_iso_of_isHInducedDiagram {J : Type*} [Category J]
    {c : CenteredBimod.HComposite M N cC cD Q} {c' : CenteredBimod.HComposite M' N' cC cD Q'}
    {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')} {Φ₃ Φ₃' : J ⥤ (Q ⟶ Q')}
    (h : CenteredBimod.IsHInducedDiagram c c' Φ₁ Φ₂ Φ₃)
    (h' : CenteredBimod.IsHInducedDiagram c c' Φ₁ Φ₂ Φ₃') : Nonempty (Φ₃ ≅ Φ₃') := by
  obtain ⟨e, hn, hb, hl, hr, hs⟩ := h
  obtain ⟨e', hn', hb', hl', hr', hs'⟩ := h'
  have h2 (j : J) (m : M.carrier) (n : N.carrier) :
      (c'.functor.functor.map ((𝟙 (Φ₁.obj j) : Φ₁.obj j ⟶ Φ₁.obj j).1.app m)).app
            ((Φ₂.obj j).toHom.toBimoduleFunctor.toFunctor.obj n) ≫
          (c'.functor.functor.obj ((Φ₁.obj j).toHom.toBimoduleFunctor.toFunctor.obj m)).map
            ((𝟙 (Φ₂.obj j) : Φ₂.obj j ⟶ Φ₂.obj j).1.app n) = 𝟙 _ := by
    change (c'.functor.functor.map (𝟙 _)).app _ ≫ (c'.functor.functor.obj _).map (𝟙 _) = 𝟙 _
    simp
  choose γ hγ using fun j => exists_hom_hinduced c c' (e j) (hn j) (hb j) (hl j) (hr j) (e' j)
    (hn' j) (hb' j) (hl' j) (hr' j) (𝟙 (Φ₁.obj j)) (𝟙 (Φ₂.obj j))
  choose γ' hγ' using fun j => exists_hom_hinduced c c' (e' j) (hn' j) (hb' j) (hl' j) (hr' j) (e j)
    (hn j) (hb j) (hl j) (hr j) (𝟙 (Φ₁.obj j)) (𝟙 (Φ₂.obj j))
  have h3 (j : J) (m : M.carrier) (n : N.carrier) :
      (γ j).1.app ((c.functor.functor.obj m).obj n) = (e j m n).hom ≫ (e' j m n).inv := by
    rw [Iso.eq_comp_inv, hγ, h2, Category.comp_id]
  have h4 (j : J) (m : M.carrier) (n : N.carrier) :
      (γ' j).1.app ((c.functor.functor.obj m).obj n) = (e' j m n).hom ≫ (e j m n).inv := by
    rw [Iso.eq_comp_inv, hγ', h2, Category.comp_id]
  refine ⟨NatIso.ofComponents (fun j => ⟨γ j, γ' j, hom_ext_hcomposite c fun m n => ?_,
    hom_ext_hcomposite c fun m n => ?_⟩) fun {i j} s => hom_ext_hcomposite c fun m n => ?_⟩
  · change (γ j).1.app _ ≫ (γ' j).1.app _ = 𝟙 _
    simp [h3, h4]
  · change (γ' j).1.app _ ≫ (γ j).1.app _ = 𝟙 _
    simp [h3, h4]
  · change (Φ₃.map s).1.app _ ≫ (γ j).1.app _ = (γ i).1.app _ ≫ (Φ₃'.map s).1.app _
    rw [h3, h3, ← Category.assoc, Iso.comp_inv_eq, hs, Category.assoc, Category.assoc, hs',
      Iso.inv_hom_id_assoc]

/-- **Two diagrams of centred bimodule functors induce exactly one diagram**, up to isomorphism,
between composites along the middle braided tensor category. -/
theorem exists_isHInducedDiagram_forall_nonempty_iso {J : Type*} [Category J]
    (c : CenteredBimod.HComposite M N cC cD Q) (c' : CenteredBimod.HComposite M' N' cC cD Q')
    (Φ₁ : J ⥤ (M ⟶ M')) (Φ₂ : J ⥤ (N ⟶ N')) :
    ∃ Φ₃ : J ⥤ (Q ⟶ Q'), CenteredBimod.IsHInducedDiagram c c' Φ₁ Φ₂ Φ₃ ∧
      ∀ Φ₃' : J ⥤ (Q ⟶ Q'), CenteredBimod.IsHInducedDiagram c c' Φ₁ Φ₂ Φ₃' →
        Nonempty (Φ₃ ≅ Φ₃') := by
  choose H hH using fun j => exists_isHInducedFunctor c c' (Φ₁.obj j) (Φ₂.obj j)
  choose e hn hb hl hr using hH
  choose γ hγ using fun i j (s : i ⟶ j) => exists_hom_hinduced c c' (e i) (hn i) (hb i) (hl i)
    (hr i) (e j) (hn j) (hb j) (hl j) (hr j) (Φ₁.map s) (Φ₂.map s)
  let Φ₃ : J ⥤ (Q ⟶ Q') :=
    { obj := H
      map := fun {i j} s => γ i j s
      map_id := fun j => hom_ext_hcomposite c fun m n => by
        rw [← cancel_mono (e j m n).hom, hγ, Φ₁.map_id, Φ₂.map_id]
        change _ ≫ (c'.functor.functor.map (𝟙 _)).app _ ≫ (c'.functor.functor.obj _).map (𝟙 _) =
          𝟙 _ ≫ _
        simp
      map_comp := fun {i j l} s t => hom_ext_hcomposite c fun m n => by
        rw [← cancel_mono (e l m n).hom, hγ, Φ₁.map_comp, Φ₂.map_comp]
        change _ ≫ (c'.functor.functor.map (_ ≫ _)).app _ ≫ (c'.functor.functor.obj _).map (_ ≫ _) =
          ((γ i j s).1.app _ ≫ (γ j l t).1.app _) ≫ _
        simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, NatTrans.naturality_assoc,
          hγ, reassoc_of% (hγ i j s m n)] }
  have h : CenteredBimod.IsHInducedDiagram c c' Φ₁ Φ₂ Φ₃ := ⟨e, hn, hb, hl, hr, hγ _ _⟩
  exact ⟨Φ₃, h, fun _ => nonempty_iso_of_isHInducedDiagram h⟩

end BraidedDualizability
