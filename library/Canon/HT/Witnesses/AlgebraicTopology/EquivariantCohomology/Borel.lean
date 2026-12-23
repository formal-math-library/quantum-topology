import Canon.AlgebraicTopology.EquivariantCohomology.Borel
import Canon.AlgebraicTopology.EquivariantCohomology.Borel.Sanity
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.LocallyConstant.Algebra

universe u

open CategoryTheory Limits MonoidalCategory TopCat Opposite SimplexCategory

namespace HT.Witnesses.AlgebraicTopology.EquivariantCohomology.Borel

open Action Action.Sanity.EquivariantBorel

section Cell

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The one-cell `G`-space `G/H × D⁰`. -/
noncomputable abbrev orbitCell (H : Subgroup G) : Action TopCat.{u} G :=
  orbit G H ⊗ trivial G (disk.{u} 0)

/-- The two-stage filtration `∅ ⟶ G/H × D⁰`. -/
noncomputable def orbitSkeleton (H : Subgroup G) : Fin 2 → Action TopCat.{u} G
  | 0 => empty G
  | 1 => orbitCell H

instance (H : Subgroup G) : IsEmpty (orbitSkeleton H (Fin.castSucc (0 : Fin 1))).V :=
  inferInstanceAs (IsEmpty (empty G).V)

/-- The map out of an empty `G`-space. -/
def fromEmpty {X Y : Action TopCat.{u} G} [IsEmpty X.V] : X ⟶ Y where
  hom := TopCat.ofHom ⟨isEmptyElim, continuous_of_discreteTopology⟩
  comm _ := TopCat.ext fun x => isEmptyElim x

omit [TopologicalSpace G] [IsTopologicalGroup G] in
lemma fromEmpty_ext {X Y : Action TopCat.{u} G} [IsEmpty X.V] (f g : X ⟶ Y) : f = g :=
  Action.Hom.ext (TopCat.ext fun x => isEmptyElim x)

instance {X Y : Action TopCat.{u} G} [IsEmpty Y.V] (f : X ⟶ Y) : Epi f :=
  ⟨fun _ _ _ => fromEmpty_ext _ _⟩

/-- `G/H × D⁰`, one equivariant `0`-cell of isotropy `H` attached to `∅`, as a finite `G`-CW
complex. -/
noncomputable def orbitCellComplex (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    FiniteCellComplex (orbitCell H) where
  cells := 1
  skeleton := orbitSkeleton H
  isEmpty_skeleton_zero := inferInstanceAs (IsEmpty (empty G).V)
  isotropy _ := H
  isClosed_isotropy _ := hH
  dim _ := 0
  attach := fun | 0 => fromEmpty
  incl := fun | 0 => fromEmpty
  characteristic := fun | 0 => 𝟙 _
  isPushout := fun | 0 => (@IsPushout.of_horiz_isIso_epi _ _ _ _ _ _ _ _ _ _ inferInstance
    (IsIso.id (orbitCell H)) ⟨fromEmpty_ext _ _⟩)
  iso := Iso.refl _
  continuous_action := by
    change Continuous fun p : G × ((G ⧸ H) × disk.{u} 0) => (p.1 • p.2.1, p.2.2)
    exact (continuous_smul.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)

end Cell

/-- The circle `T = S¹` acting on itself by rotation, as one free `T`-cell `T/1 × D⁰`: a
nonempty finite `T`-CW complex (Lurie, A survey of elliptic cohomology, §3.4, finite `T`-space). -/
noncomputable def circleFreeCell : FiniteCellComplex (orbitCell (⊥ : Subgroup Circle)) :=
  orbitCellComplex ⊥ (by rw [Subgroup.coe_bot]; exact isClosed_singleton)

section Bar

open Simplicial

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable (G) in
/-- The bifunctor `([m], [n]) ↦ Gᵐ⁺¹ × Δⁿ` whose coend is `|B(G, G, *)|`. -/
noncomputable abbrev barBifunctor :=
  (realizationBifunctor (𝟭 SimplexCategory)).obj
    (homogeneousBar G (𝟙_ (Action TopCat.{u} G)) ⋙ Action.forget _ _)

/-- The point `|(g₀, …, gₙ), t|` of `|B(G, G, *)|`. -/
noncomputable def barPoint {n : SimplexCategory} (x : Fin (n.len + 1) → G)
    (t : toTop.{u}.obj n) : (barEG G).V :=
  coend.ι (barBifunctor G) n ((x, PUnit.unit), t)

lemma continuous_barPoint {n : SimplexCategory} (x : Fin (n.len + 1) → G) :
    Continuous (barPoint (n := n) x) :=
  (coend.ι (barBifunctor G) n).hom.continuous.comp (continuous_const.prodMk continuous_id)

/-- The face identification `|θ^* x, t| = |x, θ_* t|`. -/
lemma barPoint_comp {m n : SimplexCategory} (θ : m ⟶ n) (x : Fin (n.len + 1) → G)
    (t : toTop.{u}.obj m) : barPoint (x ∘ θ.toOrderHom) t = barPoint x (toTop.map θ t) :=
  ConcreteCategory.congr_hom (coend.condition (barBifunctor G) θ) ((x, PUnit.unit), t)

/-- A continuous `Bool`-valued function takes the same value at `|x, t|` and at the vertex
`|x ∘ θ, *|`, for any vertex `θ : [0] ⟶ [n]`. -/
lemma barPoint_vertex {h : (barEG G).V → Bool} (hh : Continuous h) {n : SimplexCategory}
    (x : Fin (n.len + 1) → G) (t : toTop.{u}.obj n) (θ : ⦋0⦌ ⟶ n) :
    h (barPoint x t) = h (barPoint (x ∘ θ.toOrderHom) default) := by
  rw [barPoint_comp]
  exact PreconnectedSpace.constant inferInstance (hh.comp (continuous_barPoint x))

/-- `|B(G, G, *)|` is connected: every simplex is, and the edge `(g, 1)` joins each vertex `(g)`
to the vertex `(1)`. -/
instance preconnectedSpace_barEG : PreconnectedSpace (barEG G).V := by
  refine preconnectedSpace_of_forall_constant fun h hh => ?_
  let c := h (barPoint (n := ⦋0⦌) (fun _ => (1 : G)) default)
  have hv (g : G) : h (barPoint (n := ⦋0⦌) (fun _ => g) default) = c := by
    let x : Fin 2 → G := ![g, 1]
    have h0 := barPoint_vertex hh (n := ⦋1⦌) x (Classical.arbitrary _) (SimplexCategory.const _ _ 0)
    have h1 := barPoint_vertex hh (n := ⦋1⦌) x (Classical.arbitrary _) (SimplexCategory.const _ _ 1)
    exact h0.symm.trans h1
  have key : TopCat.ofHom ⟨fun p => ULift.up.{u} (h p), continuous_uliftUp.comp hh⟩ =
      (TopCat.ofHom ⟨fun _ => ULift.up.{u} c, continuous_const⟩ :
        (barEG G).V ⟶ TopCat.of (ULift.{u} Bool)) := by
    refine coend.hom_ext fun n => ?_
    ext ⟨⟨x, ⟨⟩⟩, t⟩
    change h (barPoint x t) = c
    rw [barPoint_vertex hh x t (SimplexCategory.const _ _ 0)]
    exact hv (x 0)
  intro p q
  have hp := congrArg ULift.down (ConcreteCategory.congr_hom key p)
  have hq := congrArg ULift.down (ConcreteCategory.congr_hom key q)
  exact hp.trans hq.symm

end Bar

/-- `H⁰(−; ℤ)` as locally constant `ℤ`-valued functions, contravariant by pullback. -/
noncomputable def locallyConstantInt : TopCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj X := AddCommGrpCat.of (LocallyConstant X.unop ℤ)
  map f := AddCommGrpCat.ofHom (LocallyConstant.comapAddMonoidHom f.unop.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

section Naturality

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The projection `EG × A ⟶ A`. -/
noncomputable def barSnd (A : Action TopCat.{u} G) : barEG G ⊗ A ⟶ A where
  hom := TopCat.ofHom ⟨Prod.snd, continuous_snd⟩
  comm _ := rfl

/-- The comparison `EG ×_G A ⟶ A/G`, `[e, a] ↦ [a]`. -/
noncomputable def borelToOrbit (A : Action TopCat.{u} G) :
    (borelSpace G).obj A ⟶ orbitSpace.obj A :=
  orbitSpace.map (barSnd A)

/-- The base vertex `|(1), *|` of `EG`. -/
noncomputable def barBase : (barEG G).V := barPoint (n := SimplexCategory.mk 0) (fun _ => 1) default

/-- A locally constant function on `EG ×_G A` does not see the `EG` coordinate. -/
lemma locallyConstant_borel_apply {A : Action TopCat.{u} G}
    (f : LocallyConstant ((borelSpace G).obj A) ℤ) (e e' : (barEG G).V) (a : A.V) :
    f (Quot.mk _ (e, a)) = f (Quot.mk _ (e', a)) :=
  (f.comap (⟨fun e => Quot.mk _ (e, a), continuous_quot_mk.comp
    (continuous_id.prodMk continuous_const)⟩ : C((barEG G).V, (borelSpace G).obj A))
    ).apply_eq_of_preconnectedSpace e e'

/-- A locally constant function on `EG ×_G A` descends to `A/G`. -/
noncomputable def descend {A : Action TopCat.{u} G}
    (f : LocallyConstant ((borelSpace G).obj A) ℤ) : LocallyConstant (orbitSpace.obj A) ℤ where
  toFun := Quot.lift (fun a => f (Quot.mk _ (barBase, a))) fun a b ⟨g, hg⟩ => by
    subst hg
    exact (congrArg f (Quot.sound ⟨g, rfl⟩)).trans (locallyConstant_borel_apply f
      (TopCat.Hom.hom ((barEG G).ρ g) barBase) barBase _)
  isLocallyConstant := (IsLocallyConstant.iff_continuous _).2 <|
    continuous_quot_lift _ (f.continuous.comp
      (continuous_quot_mk.comp (continuous_const.prodMk continuous_id)))

/-- Pullback along `EG ×_G A ⟶ A/G` is an isomorphism on locally constant functions. -/
noncomputable def borelToOrbitEquiv (A : Action TopCat.{u} G) :
    LocallyConstant (orbitSpace.obj A) ℤ ≃+ LocallyConstant ((borelSpace G).obj A) ℤ where
  __ := LocallyConstant.comapAddMonoidHom (borelToOrbit A).hom
  invFun := descend
  left_inv _ := LocallyConstant.ext <| Quot.ind fun _ => rfl
  right_inv f := LocallyConstant.ext <| Quot.ind fun ⟨e, a⟩ =>
    locallyConstant_borel_apply f barBase e a

variable (G) in
/-- `H⁰(EG ×_G A) ≅ H⁰(A/G)`, natural in the `G`-space `A`. -/
noncomputable def borelH0Iso :
    (borelSpace G).op ⋙ locallyConstantInt.{u} ≅ orbitSpace.op ⋙ locallyConstantInt.{u} :=
  (NatIso.ofComponents (fun A => (borelToOrbitEquiv A.unop).toAddCommGrpIso) fun _ => by
    ext φ : 2
    exact LocallyConstant.ext <| Quot.ind fun _ => rfl).symm

variable (G) in
/-- The comparison for the zero functor. -/
noncomputable def borelZeroIso :
    (borelSpace G).op ⋙ (Functor.const TopCat.{u}ᵒᵖ).obj (AddCommGrpCat.of PUnit.{u + 1}) ≅
      orbitSpace.op ⋙ (Functor.const TopCat.{u}ᵒᵖ).obj (AddCommGrpCat.of PUnit.{u + 1}) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

end Naturality

/-- `H⁰(−; ℤ)` in degree `0` and zero in every other degree: the degree-`0` part of ordinary
cohomology `Hⁿ(−; ℤ)`. -/
noncomputable def degreeZeroH : ℤ → TopCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} := fun n =>
  if n = 0 then locallyConstantInt else (Functor.const _).obj (AddCommGrpCat.of PUnit.{u + 1})

section Naturality

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable (G) in
/-- `E_Gⁿ(A) ≅ Eⁿ(A/G)` for `E = degreeZeroH`, natural in the `G`-space `A`. -/
noncomputable def borelDegreeZeroIso (n : ℤ) :
    (borelSpace G).op ⋙ degreeZeroH.{u} n ≅ orbitSpace.op ⋙ degreeZeroH.{u} n :=
  if h : n = 0 then
    eqToIso (by rw [degreeZeroH, if_pos h]) ≪≫ borelH0Iso G ≪≫
      eqToIso (by rw [degreeZeroH, if_pos h])
  else
    eqToIso (by rw [degreeZeroH, if_neg h]) ≪≫ borelZeroIso G ≪≫
      eqToIso (by rw [degreeZeroH, if_neg h])

variable (G) in
/-- Borel equivariant cohomology of `degreeZeroH` (`H⁰(−; ℤ)` in degree `0`) has the expected
naturality for free actions: `H⁰(EG ×_G X) ≅ H⁰(X/G)`, natural in principal `G`-spaces `X`. -/
noncomputable def borelFreeActionNaturality :
    FreeActionNaturality (G := G) degreeZeroH.{u} (fun n => (borelSpace G).op ⋙ degreeZeroH.{u} n) where
  iso n := Functor.isoWhiskerLeft (ObjectProperty.ι (IsPrincipal (G := G))).op
    (borelDegreeZeroIso G n)

end Naturality

/-- Borel equivariant cohomology for the circle group `T` acting on principal `T`-spaces `X`:
`H⁰_T(X) = H⁰(ET ×_T X) ≅ H⁰(X/T)` (locally constant `ℤ`-valued functions), naturally in `X`, the
other degrees being zero (Lurie, §2: the expected naturality of `A_T` for free actions). -/
noncomputable def circleBorelH0 :
    FreeActionNaturality (G := Circle) degreeZeroH.{0} (fun n => (borelSpace Circle).op ⋙ degreeZeroH.{0} n) :=
  borelFreeActionNaturality Circle

end HT.Witnesses.AlgebraicTopology.EquivariantCohomology.Borel

