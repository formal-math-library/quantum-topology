import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.SymmetricMonoidal
import Canon.DerivedGeometry.SurfaceTFT.Proofs.TensorColimits.PairFibres
import Canon.DerivedGeometry.SurfaceTFT.Proofs.TensorColimits.PairTensor
import Canon.Lemmas.InfinityCat.CartesianEdgeOp
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction

/-!
# The tensor with a fixed member has a right adjoint

The functor associated to the edge of the interval in the correspondence of pairs is left adjoint
to taking colimit preserving functors out of the fixed member, and agrees with the tensor of
presentable quasicategories with that member (Lurie, *Higher algebra*, Remark 4.8.1.18).

## Main results

* `FieldTheoryResults.SurfaceTFT.PairCategory.exists_associatedFunctor_tensor`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite InfinityCat InfinityCat.PresentableFamily
open SSet hiding fullSubcomplex core

noncomputable section

namespace FieldTheoryResults.SurfaceTFT.PairCategory

variable (V : PresentableObj.{w, u})

/-- The edge of the interval. -/
def sideEdge : Edge (sideVertex.{u} 0) (sideVertex.{u} 1) :=
  Edge.mk (ComposableArrows.mk₁ (C := Side.{u}) (X₀ := ⟨0⟩) (X₁ := ⟨1⟩)
    (InducedCategory.homMk (homOfLE (ULift.up_le.2 (show (0 : Fin 2) ≤ 1 from Fin.zero_le _)))))
    (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)

/-- An edge of the sides from the first to the second is the edge of the interval. -/
theorem eq_sideEdge (f : (nerve Side.{u}) _⦋1⦌) (h₀ : f.obj 0 = ⟨0⟩) (h₁ : f.obj 1 = ⟨1⟩) :
    f = sideEdge.edge :=
  ComposableArrows.ext₁ h₀ h₁ (side_hom_subsingleton.elim _ _)

/-- The points of the sides: two for the pairs and one for the families with one member. -/
def sidePoints : Side.{u} ⥤ FinPtd.{u + 1} where
  obj s := FinPtd.of (2 - s.down.val)
  map {_ t} _ i := some ⟨i.val % (2 - t.down.val), Nat.mod_lt _ (by omega)⟩
  map_id s := by
    obtain ⟨s⟩ := s
    fin_cases s <;> (funext i; fin_cases i <;> rfl)
  map_comp {r s t} f g := by
    have hf : r.down ≤ s.down := ULift.up_le.1 (leOfHom f.hom)
    have hg : s.down ≤ t.down := ULift.up_le.1 (leOfHom g.hom)
    obtain ⟨r⟩ := r
    obtain ⟨s⟩ := s
    obtain ⟨t⟩ := t
    fin_cases r <;> fin_cases s <;> fin_cases t <;>
      first
        | exact absurd hf (by decide)
        | exact absurd hg (by decide)
        | (funext i; fin_cases i <;> rfl)

/-- The points of the sides, on nerves. -/
def sidePointsMap : nerve Side.{u} ⟶ NFin.{u + 1} where
  app _ := ↾fun x => x ⋙ sidePoints

/-- The index map of a member is that of the sides. -/
theorem index_map {x y : (subcategory V).Obj} (f : x ⟶ y)
    (h : indexFunctor.{w, u}.obj (familyOf V x) = sidePoints.obj (sideOf x))
    (h' : sidePoints.obj (sideOf y) = indexFunctor.{w, u}.obj (familyOf V y)) :
    indexFunctor.{w, u}.map f.1 = eqToHom h ≫ sidePoints.map ((side V).map f) ≫ eqToHom h' := by
  rcases x with A | A <;> rcases y with B | B
  · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    funext i
    refine (index_eq_some_of_pair V (d := op ⦋0⦌) ⟨homEquiv' _ _ f.1, f.2⟩ i).trans ?_
    fin_cases i <;> rfl
  · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    funext i
    exact (f.2 i).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  · exact False.elim f.2
  · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    funext i
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact f.2.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))

/-- The projection of the correspondence is that of the sides. -/
theorem toOperad_comp_proj :
    toOperad V ≫ PrLTensor.proj.{w, u} = toInterval V ≫ sidePointsMap.{u} := by
  ext d S
  refine CategoryTheory.Functor.ext (fun i => ?_) fun i j f => ?_
  · have hcard : ∀ x, (familyOf V x).1 = 2 - (sideOf x).down.val := by
      rintro (A | A) <;> rfl
    exact congrArg FinPtd.of (hcard (S.obj ⟨ULift.up i⟩))
  · show indexFunctor.{w, u}.map
      ((CoherentNerve.underlying (S.comp SSet (subcategory V).inclusion)).map
      (CoherentNerve.edgePath _ _ _)) = _
    exact (congrArg indexFunctor.{w, u}.map ((CoherentNerve.underlying_comp_map _ _ _).trans
      (underlying_inclusion (subcategory V) _))).trans (index_map V _ _ _)

/-- A coCartesian edge over the edge of the interval has coCartesian image in the operad. -/
theorem isCoCartesianEdge_toOperad (hB : HasUniversalBilinearMaps.{w, u})
    (hS : HasUniversalObject.{w, u}) {f : (Correspondence V) _⦋1⦌}
    (hf : IsCoCartesianEdge (toInterval V) f) (hf' : (toInterval V).app _ f = sideEdge.edge) :
    IsCoCartesianEdge PrLTensor.proj.{w, u} ((toOperad V).app _ f) := by
  have hq := PrLTensor.innerFibration_proj.{w, u}
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  obtain ⟨A, hA⟩ := exists_eq_inl V (x := f.obj ⟨⟨0⟩⟩)
    (congrArg (fun y : (nerve Side.{u}) _⦋1⦌ => y.obj 0) hf')
  obtain ⟨T, e, he⟩ := exists_universalPairHom V hB hS A
  have h₁ : (Correspondence V).δ 1 (edgeOf e) = (Correspondence V).δ 1 f := by
    refine ((δ_naturality_apply (CoherentNerve.ofNerve (subcategory V).Obj)
      (1 : Fin 2) (ComposableArrows.mk₁ e)).symm.trans ?_)
    exact CoherentNerve.vertex_ext hA.symm
  have h₂ : (toInterval V).app _ (edgeOf e) = (toInterval V).app _ f :=
    ((CoherentNerve.toNerveApp_ofOrderFunctor (isConstantOnEdges_side V) 1 _).trans
      (eq_sideEdge _ rfl rfl)).trans hf'.symm
  have hp := innerFibration_toInterval V
  have hc := isCoCartesianEdge_edgeOf he
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := hc.exists_two_simplex f h₁.symm
    ((nerve Side.{u}).σ 1 ((toInterval V).app _ f))
    ((δ_comp_σ_succ_apply (1 : Fin 2) _).trans h₂.symm) (δ_comp_σ_self_apply (1 : Fin 2) _)
  have hs : IsCoCartesianEdge (toInterval V) ((Correspondence V).δ 0 σ) :=
    IsCoCartesianEdge.second_of_triangle hp σ (hσ₂ ▸ hc) (hσ₁ ▸ hf)
  obtain ⟨I⟩ := hs.invStruct_of_invStruct_map (Edge.mk' ((Correspondence V).δ 0 σ))
    ⟨(Edge.InvStruct.invStructId (((nerve Side.{u}).δ 0) ((toInterval V).app _ f))).ofEq (by
      change _ = (toInterval V).app _ ((Correspondence V).δ 0 σ)
      rw [δ_naturality_apply, hσ]
      exact (δ_comp_σ_of_le_apply (S := nerve Side.{u}) (i := (0 : Fin 2)) (j := 0) le_rfl _).symm)⟩
  rw [← hσ₁, δ_naturality_apply]
  refine IsCoCartesianEdge.long_of_triangle hq _ ?_ ?_
  · rw [← δ_naturality_apply, hσ₂]
    exact isCoCartesianEdge_toOperad_edgeOf he
  · rw [← δ_naturality_apply]
    exact isCoCartesianEdge_of_isInvertibleEdge hq
      ((Edge.mk' ((Correspondence V).δ 0 σ)).map (toOperad V))
      (LocalizationExistence.isInvertibleEdge_app (toOperad V) ⟨I.ofEq rfl⟩)

/-- Evaluation gives Cartesian lifts of the edge of the interval. -/
theorem exists_cartesian_lift
    (hH : ∀ D : PresentableObj.{w, u}, InfinityCat.IsPresentable.{w}
      (fullSubcomplex ((ihom V.carrier).obj D.carrier)
        (cocontinuousMaps.{w} V.carrier D.carrier) : SSet.{u}))
    (y : (Correspondence V) _⦋0⦌) (hy : (toInterval V).app _ y = sideVertex 1) :
    ∃ e : (Correspondence V) _⦋1⦌, (Correspondence V).δ 0 e = y ∧
      (toInterval V).app _ e = sideEdge.edge ∧ SSet.IsCartesianEdge (toInterval V) e := by
  obtain ⟨D, hD⟩ := exists_eq_inr V (x := y.obj ⟨⟨0⟩⟩) (congrArg (fun z => z.obj 0) hy)
  refine ⟨edgeOf (evalHom (hH D)), ?_, ?_, isCartesianEdge_evalHom (hH D)⟩
  · refine (δ_naturality_apply (CoherentNerve.ofNerve (subcategory V).Obj)
      (0 : Fin 2) (ComposableArrows.mk₁ (evalHom (hH D)))).symm.trans ?_
    exact CoherentNerve.vertex_ext hD.symm
  · exact (CoherentNerve.toNerveApp_ofOrderFunctor (isConstantOnEdges_side V) 1 _).trans
      (eq_sideEdge _ rfl rfl)

/-- **The functor of the correspondence is a left adjoint that computes the tensor.** -/
theorem exists_associatedFunctor_tensor (hB : HasUniversalBilinearMaps.{w, u})
    (hS : HasUniversalObject.{w, u})
    (hH : ∀ D : PresentableObj.{w, u}, InfinityCat.IsPresentable.{w}
      (fullSubcomplex ((ihom V.carrier).obj D.carrier)
        (cocontinuousMaps.{w} V.carrier D.carrier) : SSet.{u}))
    (T : (fibre PrLTensor.proj.{w, u} (NFin.pt 2) : SSet.{u + 1}) ⟶
      fibre PrLTensor.proj.{w, u} (NFin.pt 1))
    (hT : IsAssociatedFunctor PrLTensor.proj.{w, u} (NFin.fold 2) T) :
    ∃ F : (fibre (toInterval V) (sideVertex 0) : SSet.{u + 1}) ⟶
        fibre (toInterval V) (sideVertex 1),
      (∀ (K : SSet.{u + 1}) (q : K ⟶ fibre (toInterval V) (sideVertex 0))
        (c : (coconeSpace q) _⦋0⦌), IsColimitCocone c → MapsToColimit F c) ∧
      AreNaturallyEquivalent (toPair V ≫ T) (F ≫ toSingle V) := by
  have := innerFibration_toInterval V
  have hproj : IsCoCartesianFibration PrLTensor.proj.{w, u} :=
    PrLTensor.isCoCartesianFibration_proj hB hS
  obtain ⟨F, hF⟩ :=
    (isCoCartesianFibration_toInterval V hB hS).exists_isAssociatedFunctor sideEdge.{u}
  obtain ⟨G, ⟨a⟩⟩ := exists_adjunction_associatedFunctor (p := toInterval V) sideEdge.{u}
    inferInstance inferInstance F hF (exists_cartesian_lift V hH)
  refine ⟨F, fun K q c hc => a.mapsToColimit hc, ?_⟩
  obtain ⟨h, ⟨hp, hc⟩, h₀, h₁⟩ := hF
  obtain ⟨h', ⟨hq', hc'⟩, h₀', h₁'⟩ := hT
  have hobj : ∀ k, (toInterval V).app _
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)) = sideEdge.{u}.edge := fun k => by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hp, lift_snd_assoc, Category.id_comp,
      Equiv.apply_symm_apply]
  have hfold : (h ≫ toOperad V) ≫ PrLTensor.proj.{w, u} =
      snd _ _ ≫ SSet.yonedaEquiv.symm (NFin.fold.{u + 1} 2).edge := by
    rw [Category.assoc, toOperad_comp_proj, ← Category.assoc, hp, Category.assoc,
      SSet.yonedaEquiv_symm_comp]
    refine congrArg (fun t => snd _ _ ≫ SSet.yonedaEquiv.symm t) ?_
    exact ComposableArrows.ext₁ rfl rfl (funext fun i => by fin_cases i <;> rfl)
  refine hproj.areNaturallyEquivalent_transport (NFin.fold 2)
    (h := toPair V ▷ Δ[1] ≫ h') (h' := h ≫ toOperad V)
    ⟨(Category.assoc _ _ _).trans ((congrArg (toPair V ▷ Δ[1] ≫ ·) hq').trans
      (whiskerRight_snd_assoc _ _ _)), fun k => ?_⟩ ⟨hfold, fun k => ?_⟩ ?_ ?_ ?_
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hc' _
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact isCoCartesianEdge_toOperad V hB hS (hc k) (hobj k)
  · refine (ι₀_comp_assoc _ _).trans ((congrArg (toPair V ≫ ·) h₀').trans ?_)
    exact (congrArg (· ≫ toOperad V) h₀).symm.trans (Category.assoc _ _ _)
  · exact (ι₁_comp_assoc _ _).trans ((congrArg (toPair V ≫ ·) h₁').trans
      (Category.assoc _ _ _).symm)
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ toOperad V) h₁)).trans
      ((Category.assoc _ _ _).trans (Category.assoc _ _ _).symm)

end FieldTheoryResults.SurfaceTFT.PairCategory
