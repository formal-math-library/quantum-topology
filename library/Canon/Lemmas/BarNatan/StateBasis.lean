/-
The chains of the Khovanov complex of a link diagram over a ring, on the basis of its enhanced
states.
-/
import Canon.Lemmas.BarNatan.BracketMapHom
import Canon.Lemmas.BarNatan.HomologyBaseChange
import Canon.Lemmas.BarNatan.KhovanovDetect
import Canon.Lemmas.BarNatan.MovieCompEntry
import Canon.Lemmas.BarNatan.ShiftedCircle
import Mathlib.LinearAlgebra.StdBasis

/-!
# The basis of enhanced states of the Khovanov complex over a ring

For a commutative ring `R` and a link diagram `D` the complex over `R` of the bracket of `D` has
in degree `p` the basis of the pairs `(s, S)` of a state `s` of height `p + n₋` and a set `S` of
loops of its smoothing.  In this basis the differential has the signed entries of the edge
cobordisms, a chain map given by entries has their matrices, and the homogeneous chains of degree
`q` are spanned by the basis vectors of degree `q`.

## Main definitions

* `BarNatan.OrientedTangleDiagram.LayerState`: the states of the layer of a degree.
* `BarNatan.OrientedTangleDiagram.chainsOver`: the complex over `R` of the bracket.
* `BarNatan.OrientedTangleDiagram.stateBasis`: the basis of enhanced states.

## Main results

* `BarNatan.OrientedTangleDiagram.repr_d_stateBasis`: the differential in this basis.
* `BarNatan.OrientedTangleDiagram.repr_bracketMap_stateBasis`: a chain map given by entries.
* `BarNatan.OrientedTangleDiagram.homogeneousChainsOver_eq_span`: the homogeneous chains.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

variable (R : Type) [CommRing R]

/-- The component in a summand of the image of a chain of a formal direct sum over `R`. -/
theorem formalSumCoordsOver_map {M N : Mat_ (Cob3l 0)} (f : M ⟶ N)
    (x : (Mat_.lift (khovanovTQFTOver R ⋙ GradedModuleCatB.forget)).obj M) (b : N.ι)
    (T : Finset (N.X b).smoothing.Loop) :
    formalSumCoordsOver R N
        (((Mat_.lift (khovanovTQFTOver R ⋙ GradedModuleCatB.forget)).map f).hom x) b T =
      ∑ a, ∑ S, formalSumCoordsOver R M x a S * (Cob3l.khovanovCoeff (f a b) S T : R) := by
  rw [formalSumCoordsOver_apply, π_lift_map_over]
  refine (Finset.sum_apply T _ _).trans (Finset.sum_congr rfl fun a _ => ?_)
  refine (Cob3l.khovanovTQFTOver_map_apply R (f a b) _ T).trans
    (Finset.sum_congr rfl fun S _ => ?_)
  rw [← formalSumCoordsOver_apply]

namespace OrientedTangleDiagram

variable {D D' : OrientedTangleDiagram []}

/-- The states of the layer of degree `p`: those of height `p + n₋`. -/
abbrev LayerState (D : OrientedTangleDiagram []) (p : ℤ) : Type :=
  {s : D.State // (cubeHeight s : ℤ) = p + D.numNegative}

/-- The complex over `R` that Khovanov's field theory makes of the bracket of a diagram. -/
abbrev chainsOver (D : OrientedTangleDiagram []) (so : LinearOrder D.State) :
    CochainComplex (ModuleCat.{0} R) ℤ :=
  tqftComplexOver R ((toKob 0).obj (khovanovBracket D Fin.instLinearOrder so))

variable (so : LinearOrder D.State) (so' : LinearOrder D'.State)

/-- The positions in the list of a layer are its states. -/
def layerStateEquiv (p : ℤ) :
    Fin (cubeLayer D.Crossing D.numNegative p).card ≃ D.LayerState p :=
  letI := so
  ((cubeLayer D.Crossing D.numNegative p).orderIsoOfFin rfl).toEquiv.trans
    (Equiv.subtypeEquivRight fun _ => mem_cubeLayer_iff _ _ _)

/-- The state at a position of the list of a layer. -/
theorem coe_layerStateEquiv (p : ℤ) (a : Fin (cubeLayer D.Crossing D.numNegative p).card) :
    (layerStateEquiv so p a).1 = cubeVertex so D.numNegative p a :=
  rfl

/-- The coordinates of the chains of degree `p` at the enhanced states. -/
def stateCoords (p : ℤ) :
    (D.chainsOver R so).X p ≃ₗ[R]
      ∀ s : D.LayerState p, Finset (D.smoothing s.1).Loop → R :=
  (formalSumCoordsOver R _).trans
    (LinearEquiv.piCongrLeft R (fun s : D.LayerState p => Finset (D.smoothing s.1).Loop → R)
      (layerStateEquiv so p))

/-- The coordinates at the state in a position of the list of a layer. -/
theorem stateCoords_layerStateEquiv (p : ℤ) (x : (D.chainsOver R so).X p)
    (a : Fin (cubeLayer D.Crossing D.numNegative p).card)
    (S : Finset (D.smoothing (cubeVertex so D.numNegative p a)).Loop) :
    stateCoords R so p x (layerStateEquiv so p a) S =
      formalSumCoordsOver R (((toKob 0).obj
        (khovanovBracket D Fin.instLinearOrder so)).obj.X p) x a S :=
  congrFun (Equiv.piCongrLeft_apply_apply
    (fun s : D.LayerState p => Finset (D.smoothing s.1).Loop → R) (layerStateEquiv so p) _ a) S

/-- The basis of enhanced states of the chains of degree `p`. -/
def stateBasis (p : ℤ) :
    Module.Basis (Σ s : D.LayerState p, Finset (D.smoothing s.1).Loop) R
      ((D.chainsOver R so).X p) :=
  (Pi.basis fun s : D.LayerState p =>
    Pi.basisFun R (Finset (D.smoothing s.1).Loop)).map (stateCoords R so p).symm

/-- The coefficients in the basis of enhanced states are the coordinates. -/
theorem stateBasis_repr (p : ℤ) (x : (D.chainsOver R so).X p) (s : D.LayerState p)
    (S : Finset (D.smoothing s.1).Loop) :
    (stateBasis R so p).repr x ⟨s, S⟩ = stateCoords R so p x s S := by
  simp [stateBasis]

/-- The component at a position of a chain is its coefficient at the state in that position. -/
theorem stateBasis_repr_layerStateEquiv (p : ℤ) (x : (D.chainsOver R so).X p)
    (a : Fin (cubeLayer D.Crossing D.numNegative p).card)
    (S : Finset (D.smoothing (cubeVertex so D.numNegative p a)).Loop) :
    (stateBasis R so p).repr x ⟨layerStateEquiv so p a, S⟩ =
      formalSumCoordsOver R (((toKob 0).obj
        (khovanovBracket D Fin.instLinearOrder so)).obj.X p) x a S :=
  (stateBasis_repr R so p x (layerStateEquiv so p a) S).trans
    (stateCoords_layerStateEquiv R so p x a S)

/-- A morphism of the chain objects that has, between the states of two layers, the entries `f`,
has the matrices of `f` in the bases of enhanced states. -/
theorem repr_lift_map_stateBasis (p p' : ℤ)
    (g : ((toKob 0).obj (khovanovBracket D Fin.instLinearOrder so)).obj.X p ⟶
      ((toKob 0).obj (khovanovBracket D' Fin.instLinearOrder so')).obj.X p')
    (f : ∀ (s : D.LayerState p) (s' : D'.LayerState p'),
      Cob3l.of (D.smoothing s.1) ⟶ Cob3l.of (D'.smoothing s'.1))
    (hg : ∀ a b, g a b = f (layerStateEquiv so p a) (layerStateEquiv so' p' b))
    (s : D.LayerState p) (S : Finset (D.smoothing s.1).Loop)
    (s' : D'.LayerState p') (S' : Finset (D'.smoothing s'.1).Loop) :
    (stateBasis R so' p').repr
        (((Mat_.lift (khovanovTQFTOver R ⋙ GradedModuleCatB.forget)).map g).hom
          (stateBasis R so p ⟨s, S⟩)) ⟨s', S'⟩ =
      (Cob3l.khovanovCoeff (f s s') S S' : R) := by
  classical
  obtain ⟨a₀, rfl⟩ := (layerStateEquiv so p).surjective s
  obtain ⟨b, rfl⟩ := (layerStateEquiv so' p').surjective s'
  refine (stateBasis_repr_layerStateEquiv R so' p' _ b S').trans
    ((formalSumCoordsOver_map R g _ b S').trans ?_)
  have hcoe : ∀ (a : Fin (cubeLayer D.Crossing D.numNegative p).card)
      (T : Finset (D.smoothing (cubeVertex so D.numNegative p a)).Loop),
      formalSumCoordsOver R (((toKob 0).obj (khovanovBracket D Fin.instLinearOrder so)).obj.X p)
          (stateBasis R so p ⟨layerStateEquiv so p a₀, S⟩) a T =
        if (⟨layerStateEquiv so p a₀, S⟩ :
            Σ s : D.LayerState p, Finset (D.smoothing s.1).Loop) =
          ⟨layerStateEquiv so p a, T⟩ then 1 else 0 := fun a T => by
    refine (stateBasis_repr_layerStateEquiv R so p _ a T).symm.trans ?_
    rw [Module.Basis.repr_self, Finsupp.single_apply]
  refine (Finset.sum_eq_single a₀ (fun a _ ha => Finset.sum_eq_zero fun T _ => ?_)
    (fun h => absurd (Finset.mem_univ _) h)).trans ?_
  · refine mul_eq_zero_of_left ((hcoe a T).trans (if_neg fun h => ha ?_)) _
    exact (layerStateEquiv so p).injective (Sigma.mk.inj h).1.symm
  refine (Finset.sum_eq_single (S : Finset (D.smoothing (cubeVertex so D.numNegative p a₀)).Loop)
    (fun T _ hT => ?_) (fun h => absurd (Finset.mem_univ _) h)).trans ?_
  · refine mul_eq_zero_of_left ((hcoe a₀ T).trans (if_neg fun h => hT ?_)) _
    exact (eq_of_heq (Sigma.mk.inj h).2).symm
  refine (congrArg₂ (· * ·) ((hcoe a₀ S).trans (if_pos rfl)) ?_).trans (one_mul _)
  rw [hg a₀ b]
  rfl

/-- **The differential in the basis of enhanced states**: along an edge of the cube the signed
entry of its cobordism, and zero elsewhere. -/
theorem repr_d_stateBasis (p : ℤ) (s : D.LayerState p) (S : Finset (D.smoothing s.1).Loop)
    (s' : D.LayerState (p + 1)) (S' : Finset (D.smoothing s'.1).Loop) :
    (stateBasis R so (p + 1)).repr
        (((D.chainsOver R so).d p (p + 1)).hom (stateBasis R so p ⟨s, S⟩)) ⟨s', S'⟩ =
      if IsCubeEdge s.1 s'.1 then
        ((cubeSign Fin.instLinearOrder s.1 s'.1 *
          (D.cubeCob s.1 s'.1).khovanovEntry S S' : ℤ) : R)
      else 0 := by
  refine (repr_lift_map_stateBasis R so so p (p + 1) _
    (fun s s' => cubeEdge D.cubeEdgeMap Fin.instLinearOrder s.1 s'.1) (fun a b => ?_)
    s S s' S').trans ?_
  · change (((Cob3l.quotient 0).mapMat_).map
      ((khovanovBracket D Fin.instLinearOrder so).obj.d p (p + 1))) a b = _
    rw [show (khovanovBracket D Fin.instLinearOrder so).obj.d p (p + 1) =
      cubeD D.cubeFreeMap Fin.instLinearOrder so D.numNegative p from CochainComplex.of_d _ _ _]
    change (Cob3l.quotient 0).map (cubeEdge D.cubeFreeMap Fin.instLinearOrder
      (cubeVertex so D.numNegative p a) (cubeVertex so D.numNegative (p + 1) b))
      = cubeEdge D.cubeEdgeMap Fin.instLinearOrder
        (cubeVertex so D.numNegative p a) (cubeVertex so D.numNegative (p + 1) b)
    by_cases he : IsCubeEdge (cubeVertex so D.numNegative p a)
        (cubeVertex so D.numNegative (p + 1) b)
    · rw [cubeEdge_eq _ _ he, cubeEdge_eq _ _ he, Functor.map_zsmul]
      rfl
    · rw [cubeEdge_eq_zero _ _ he, cubeEdge_eq_zero _ _ he, Functor.map_zero]
      rfl
  by_cases he : IsCubeEdge s.1 s'.1
  · rw [if_pos he, cubeEdge_eq _ _ he]
    refine congrArg (Int.cast : ℤ → R) ?_
    refine (Cob3l.khovanovCoeff_zsmul _ _ S S').trans (congrArg (_ * ·) ?_)
    exact Cob3l.khovanovCoeff_homMk _ S S'
  · rw [if_neg he, cubeEdge_eq_zero _ _ he, Cob3l.khovanovCoeff_zero, Int.cast_zero]

/-- The chain map over `R` of a morphism of formal complexes of diagrams. -/
abbrev mapOver (φ : (toKob 0).obj (khovanovBracket D Fin.instLinearOrder so) ⟶
      (toKob 0).obj (khovanovBracket D' Fin.instLinearOrder so')) :
    D.chainsOver R so ⟶ D'.chainsOver R so' :=
  ((Mat_.lift (khovanovTQFTOver R ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
    (ComplexShape.up ℤ)).map φ.hom

/-- **A chain map given by entries** has their matrices in the bases of enhanced states. -/
theorem repr_bracketMap_stateBasis
    (f : ∀ (a : D.State) (b : D'.State), Cob3l.of (D.smoothing a) ⟶ Cob3l.of (D'.smoothing b))
    (hf : IsChainMap D D' f) (p : ℤ) (s : D.LayerState p) (S : Finset (D.smoothing s.1).Loop)
    (s' : D'.LayerState p) (S' : Finset (D'.smoothing s'.1).Loop) :
    (stateBasis R so' p).repr
        (((mapOver R so so' (bracketMap D D' so so' f hf)).f p).hom
          (stateBasis R so p ⟨s, S⟩)) ⟨s', S'⟩ =
      (Cob3l.khovanovCoeff (f s.1 s'.1) S S' : R) :=
  repr_lift_map_stateBasis R so so' p p _ (fun s s' => f s.1 s'.1)
    (fun a b => by
      rw [bracketMap_hom_f]
      exact congrFun (congrFun
        ((Category.id_comp _).trans (Category.comp_id
          (cubeMatrix f so D.numNegative p so' D'.numNegative p))) a) b) s S s' S'

/-- The chain map of a movie step in the bases of enhanced states. -/
theorem repr_movieStep_map_stateBasis (σ : MovieStep D D') (p : ℤ) (s : D.LayerState p)
    (S : Finset (D.smoothing s.1).Loop) (s' : D'.LayerState p)
    (S' : Finset (D'.smoothing s'.1).Loop) :
    (stateBasis R so' p).repr
        (((mapOver R so so' (σ.map so so')).f p).hom (stateBasis R so p ⟨s, S⟩)) ⟨s', S'⟩ =
      (Cob3l.khovanovCoeff (σ.entry s.1 s'.1) S S' : R) :=
  repr_bracketMap_stateBasis R so so' σ.entry (MovieStep.isChainMap_entry σ) p s S s' S'

/-- The chain map of a movie in the bases of enhanced states. -/
theorem repr_movie_map_stateBasis
    (ord : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    (m : Movie D D') (p : ℤ) (s : D.LayerState p) (S : Finset (D.smoothing s.1).Loop)
    (s' : D'.LayerState p) (S' : Finset (D'.smoothing s'.1).Loop) :
    (stateBasis R (ord D') p).repr
        (((mapOver R (ord D) (ord D') (m.map ord)).f p).hom (stateBasis R (ord D) p ⟨s, S⟩))
          ⟨s', S'⟩ =
      (Cob3l.khovanovCoeff (m.entry s.1 s'.1) S S' : R) := by
  rw [Movie.map_eq_bracketMap ord m]
  exact repr_bracketMap_stateBasis R _ _ m.entry m.isChainMap_entry p s S s' S'

/-- A chain map between brackets acts on the homology over `R` by the map it induces over `R`. -/
theorem homology_map_eq_homologyMap_mapOver
    (φ : (toKob 0).obj (khovanovBracket D Fin.instLinearOrder so) ⟶
      (toKob 0).obj (khovanovBracket D' Fin.instLinearOrder so')) (i : ℤ) :
    (homology (khovanovTQFTOver R ⋙ inducedFunctor GradedModuleCatB.carrier) i).map
        ((KomH.quotient (Mat_ (Cob3l 0))).map φ) =
      HomologicalComplex.homologyMap (mapOver R so so' φ) i :=
  rfl

/-- The basis vector of an enhanced state is homogeneous of the degree of the state. -/
theorem stateBasis_mem_homogeneousChainsOver (p : ℤ) (s : D.LayerState p)
    (S : Finset (D.smoothing s.1).Loop) :
    stateBasis R so p ⟨s, S⟩ ∈ homogeneousChainsOver R
      ((toKob 0).obj (khovanovBracket D Fin.instLinearOrder so)) p
        ((D.smoothing s.1).stateDegree S) := by
  classical
  let M := ((toKob 0).obj (khovanovBracket D Fin.instLinearOrder so)).obj.X p
  have key : ∀ (a : Fin (cubeLayer D.Crossing D.numNegative p).card)
      (T : Finset (D.smoothing (cubeVertex so D.numNegative p a)).Loop),
      formalSumCoordsOver R M (stateBasis R so p ⟨s, S⟩) a T ≠ 0 →
        (D.smoothing (cubeVertex so D.numNegative p a)).stateDegree T =
          (D.smoothing s.1).stateDegree S := fun a T hT => by
    rw [← stateBasis_repr_layerStateEquiv, Module.Basis.repr_self, Finsupp.single_apply] at hT
    obtain ⟨he, -⟩ := ite_ne_right_iff.1 hT
    exact (congrArg (fun e : Σ s : D.LayerState p, Finset (D.smoothing s.1).Loop =>
      (D.smoothing e.1.1).stateDegree e.2) he).symm
  refine (mem_iInf_comap_π_iff_over R _ _ _).2 fun a T hT => key a T fun h0 => hT ?_
  exact (congrFun (formalSumCoordsOver_apply R M _ a) T).symm.trans h0

/-- **The homogeneous chains of degree `q`** are spanned by the basis vectors of degree `q`. -/
theorem homogeneousChainsOver_eq_span (p q : ℤ) :
    homogeneousChainsOver R ((toKob 0).obj (khovanovBracket D Fin.instLinearOrder so)) p q =
      Submodule.span R (stateBasis R so p ''
        {e | (D.smoothing e.1.1).stateDegree e.2 = q}) := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
  · rw [Module.Basis.mem_span_image]
    rintro ⟨s, S⟩ he
    obtain ⟨a, rfl⟩ := (layerStateEquiv so p).surjective s
    refine (mem_iInf_comap_π_iff_over R _ _ _).1 hx a S fun h0 => ?_
    refine Finsupp.mem_support_iff.1 he ((stateBasis_repr R so p x _ S).trans ?_)
    exact (stateCoords_layerStateEquiv R so p x a S).trans
      ((congrFun (formalSumCoordsOver_apply R _ x a) S).trans h0)
  · rintro _ ⟨⟨s, S⟩, rfl, rfl⟩
    exact stateBasis_mem_homogeneousChainsOver R so p s S

end OrientedTangleDiagram

end BarNatan
