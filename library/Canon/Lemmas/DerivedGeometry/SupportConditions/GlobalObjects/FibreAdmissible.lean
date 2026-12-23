import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelAdmissible
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelBundle

/-!
# The classical fibres have an admissible nerve

When the kernels of the retractions generate each other, the classical fibres are base changes of
the third algebras along each map of index sets.  So they glue along points with these, their
vertex maps are smooth with theirs, and over a field of characteristic zero their nerve is
admissible when the third algebra at one point is of finite type.

## Main results

* `DerivedGeometry.SupportConditions.isPushout_fibreDiagram_map`: the base changes.
* `DerivedGeometry.SupportConditions.GluesAlongPoints.of_isPushout`: gluing moves along them.
* `DerivedGeometry.SupportConditions.exists_isAdmissible_fibreNerve_of_glues`: admissibility.
* `DerivedGeometry.SupportConditions.exists_isAdmissible_fibreNerve_of_levels`: at smooth levels.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat (IsStronglyInitial)
open DerivedGeometry.tuplePower (Index SmallIndex singleton IsLevelDiagram)
open FintypeCat (point vertex of)

noncomputable section

namespace DerivedGeometry.SupportConditions

section

variable {k : Type u} [CommRing k]

/-- **Gluing moves along base changes.** -/
theorem GluesAlongPoints.of_isPushout {V W : Index ⥤ CommAlgCat.{u} k} (π : V ⟶ W)
    (hπ : ∀ {S T : Index} (φ : S ⟶ T), IsPushout (V.map φ) (π.app S) (π.app T) (W.map φ))
    (hV : GluesAlongPoints V) : GluesAlongPoints W :=
  fun a b i j w hcover hi hj hmeet =>
    IsPushout.of_left (h₁₁ := π.app _) (v₁₁ := V.map a) (v₁₂ := W.map a)
      (((hV a b i j w hcover hi hj hmeet).flip.paste_horiz (hπ j).flip).of_iso (Iso.refl _)
        (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [π.naturality b]) (by simp) (by simp)
        (by simp [π.naturality i]))
      (W.map_comp _ _ ▸ W.map_comp _ _ ▸ congrArg W.map (ObjectProperty.hom_ext _ w).symm)
      (hπ a).flip |>.flip

variable {FA FB FC : SmallIndex.{u} ⥤ CommAlgCat.{u} k} (ε : FB ⟶ FA) (γ : FB ⟶ FC)

/-- The map from the third algebras to the classical fibres. -/
def toFibreDiagram : AsSmall.up ⋙ FC ⟶ fibreDiagram ε γ where
  app S := CommAlgCat.ofHom
    (ClassicalFibre.mk (ε.app (AsSmall.up.obj S)).hom (γ.app (AsSmall.up.obj S)).hom)

/-- **The classical fibres are base changes** of the third algebras along maps of index sets. -/
theorem isPushout_fibreDiagram_map {S T : Index} (φ : S ⟶ T)
    (hker : RingHom.ker (ε.app (AsSmall.up.obj T)).hom =
      (RingHom.ker (ε.app (AsSmall.up.obj S)).hom).map (FB.map (AsSmall.up.map φ)).hom) :
    IsPushout ((AsSmall.up ⋙ FC).map φ) ((toFibreDiagram ε γ).app S)
      ((toFibreDiagram ε γ).app T) ((fibreDiagram ε γ).map φ) := by
  have hd : ∀ c : PushoutCocone ((AsSmall.up ⋙ FC).map φ) ((toFibreDiagram ε γ).app S),
      (RingHom.ker (ε.app (AsSmall.up.obj T)).hom).map (γ.app (AsSmall.up.obj T)).hom ≤
        RingHom.ker c.inl.hom := fun c => by
    rw [hker, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro b hb
    show c.inl.hom ((γ.app (AsSmall.up.obj T)).hom ((FB.map (AsSmall.up.map φ)).hom b)) = 0
    rw [naturality_apply γ (AsSmall.up.map φ) b]
    refine (congrArg (fun q : _ ⟶ c.pt => q.hom ((γ.app (AsSmall.up.obj S)).hom b))
      c.condition).trans ((congrArg c.inr.hom ?_).trans (map_zero _))
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hb)
  refine ⟨⟨((toFibreDiagram ε γ).naturality φ)⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun c => CommAlgCat.ofHom (Ideal.Quotient.liftₐ _ c.inl.hom fun a ha => hd c ha))
    (fun c => rfl) (fun c => ?_) fun c m hm _ => ?_⟩⟩
  · refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (fun q : _ ⟶ c.pt => q.hom x) c.condition
  · refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (fun q : _ ⟶ c.pt => q.hom x) hm

end

variable {k : Type u} [Field k] [CharZero k] {FA FB FC : SmallIndex.{u} ⥤ CommAlgCat.{u} k}
  (ε : FB ⟶ FA) (γ : FB ⟶ FC)

/-- **The nerve of the classical fibres is admissible**, with smooth vertex map, when the third
algebras glue along points, are smooth along the vertex of two points and of finite type at one
point, and the kernels generate each other. -/
theorem exists_isAdmissible_fibreNerve_of_glues (hC : GluesAlongPoints (AsSmall.up ⋙ FC))
    (hsm : ((AsSmall.up ⋙ FC).map tuplePower.secondVertex).hom.toRingHom.Smooth)
    (hft : Algebra.FiniteType k (FC.obj singleton))
    (hker : ∀ {S T : SmallIndex.{u}} (φ : S ⟶ T), RingHom.ker (ε.app T).hom =
      (RingHom.ker (ε.app S).hom).map (FB.map φ).hom) :
    (∃ d, IsAdmissible (fibreNerve ε γ) d) ∧
      ((fibreNerve ε γ).map (vertex (1 : of (Fin 2)))).hom.Smooth := by
  have hπ : ∀ {S T : Index} (φ : S ⟶ T), IsPushout ((AsSmall.up ⋙ FC).map φ)
      ((toFibreDiagram ε γ).app S) ((toFibreDiagram ε γ).app T) ((fibreDiagram ε γ).map φ) :=
    fun φ => isPushout_fibreDiagram_map ε γ φ (hker _)
  let V := fibreDiagram ε γ
  have hsm' : ((levelNerve V).map (vertex (1 : of (Fin 2)))).hom.Smooth := by
    rw [show vertex (1 : of (Fin 2)) = tuplePower.secondVertex.hom from rfl, levelNerve_map]
    refine RingHom.Smooth.respectsIso.2 _
      (levelNerveIso V tuplePower.oneIndex).commRingCatIsoToRingEquiv
      (RingHom.Smooth.respectsIso.1 _
        (levelNerveIso V tuplePower.twoIndices).symm.commRingCatIsoToRingEquiv ?_)
    have := RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.2
      RingHom.Smooth.isStableUnderBaseChange
    exact MorphismProperty.of_isPushout (P := RingHom.toMorphismProperty RingHom.Smooth)
      (CommAlgCat.isPushout_forget₂ (hπ tuplePower.secondVertex).flip) hsm
  refine ⟨?_, hsm'⟩
  have hsur : Function.Surjective ((toFibreDiagram ε γ).app tuplePower.oneIndex).hom :=
    Ideal.Quotient.mk_surjective
  have hf : (algebraMap k (levelObj V point)).FiniteType :=
    RingHom.finiteType_algebraMap.2
      ((hft.of_surjective _ hsur).equiv
        (CommAlgCat.algEquivOfIso (levelObjIso V point ⟨PUnit.unit⟩)).symm)
  refine (isGroupoidNerve_levelNerve (GluesAlongPoints.of_isPushout (toFibreDiagram ε γ) hπ hC)
    hsm'.flat).exists_isAdmissible_of_smooth (algebraMap k (levelObj V point)) hf ?_ hsm'
  ext r
  exact (levelNerve_map_algebraMap V (vertex (0 : of (Fin 2))) r).trans
    (levelNerve_map_algebraMap V (vertex (1 : of (Fin 2))) r).symm

variable {W : Prestack k} [Quasicategory W.points] {z : W.points _⦋0⦌}
  {L : nerve SmallIndex.{u} ⟶ W.points}

/-- **The classical fibres over the levels of a smooth point of finite type**, as third
algebras, have an admissible nerve with smooth vertex map. -/
theorem exists_isAdmissible_fibreNerve_of_levels (hL : IsLevelDiagram L)
    (htuple : ∀ T : SmallIndex.{u}, ∃ c : ((W.pointPowers z).obj
        (op (AsSmall.down.obj T).1)) _⦋0⦌, IsStronglyInitial c ∧
      ((tuplePower.image _).app (op (AsSmall.down.obj T).1)).app _ c =
        L.app (op ⦋0⦌) (nerveEquiv.symm T) ∧
      ∀ θ : singleton ⟶ T, ∃ ω : SSet.Edge (identityPoint z)
          ((tuplePower.member _ ((AsSmall.down.map θ).hom PUnit.unit)).app _ c),
        (forgetEdge ω).edge = ((nerve.edgeMk θ).map L).edge)
    (hz : Prestack.IsSmoothPoint W z)
    (hft : Algebra.FiniteType k ((componentAlgebras (L ≫ W.proj)).obj singleton))
    (δ : FB ⟶ componentAlgebras (L ≫ W.proj))
    (hker : ∀ {S T : SmallIndex.{u}} (φ : S ⟶ T), RingHom.ker (ε.app T).hom =
      (RingHom.ker (ε.app S).hom).map (FB.map φ).hom) :
    (∃ d, IsAdmissible (fibreNerve ε δ) d) ∧
      ((fibreNerve ε δ).map (vertex (1 : of (Fin 2)))).hom.Smooth := by
  obtain ⟨c, hc, hcL⟩ := exists_tuples htuple
  obtain ⟨i⟩ := nonempty_pointLevels_iso hL hc hcL
  -- the terms are explicit, so that the gluing is not unfolded
  have hg : GluesAlongPoints (W.pointLevels hc) :=
    @Prestack.gluesAlongPoints_pointLevels k _ W z c hc
  have hg' : GluesAlongPoints (AsSmall.up ⋙ componentAlgebras (L ≫ W.proj)) :=
    @GluesAlongPoints.of_iso _ _ _ _ i @hg
  exact exists_isAdmissible_fibreNerve_of_glues ε δ @hg'
    (smooth_map_of_iso i _ (Prestack.smooth_pointLevels hc hz)) hft hker

end DerivedGeometry.SupportConditions

end
