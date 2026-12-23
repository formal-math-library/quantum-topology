import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ProductDatum
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.StrictLevels

/-!
# The levels of a product of charts

The smooth points of the datum of a product of charts have levels.  By their universal property
the edges of the datum give natural maps of the algebras of components, equal to the maps of the
datum at the one-point set, and the levels move to strict points, which give dg points of the
fibre product over the level algebras.  The natural map of the section is a pushout along each map
from one point, and the levels are flat over it.

## Main definitions and results

* `DerivedGeometry.SupportConditions.ProductLevels`: the levels with their maps and points.
* `DerivedGeometry.SupportConditions.exists_productLevels`: they exist.
* `DerivedGeometry.SupportConditions.ProductLevels.isPushout_eps`: the pushouts.
* `DerivedGeometry.SupportConditions.ProductLevels.exists_chartEdges`: the edges to the charts.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MapEdge (component)
open SSet.Truncated.HomotopyCategory (homMk)
open DerivedGeometry.tuplePower (SmallIndex singleton onePoint IsLevelDiagram)
open DerivedGeometry.Prestack (Sends)

noncomputable section

/-- An edge at equal ends has the same map. -/
theorem DerivedGeometry.Prestack.Sends.of_ofEq {k : Type u} [CommRing k] {W : Prestack k}
    {y z y' z' : W.points _⦋0⦌} (a : Edge y z) (hy : y = y') (hz : z = z') {P Q : CommAlgCat.{u} k}
    {φ : P ⟶ Q} (h : Sends (a.ofEq hy hz) φ) : Sends a φ := by
  subst hy hz
  exact h

/-- **The universal edge of an initial point**, at equal ends. -/
theorem DerivedGeometry.pointFibreProduct.universal_of_eq {X Y : SSet.{u + 1}}
    [Quasicategory X] [Quasicategory Y] (f : X ⟶ Y) {v v' : Y _⦋0⦌} (hv : v' = v)
    {c : (pointFibreProduct f v : SSet.{u + 1}) _⦋0⦌} (hc : IsStronglyInitial c) {x : X _⦋0⦌}
    (hx : c.1.1 = x) (e : Edge v' (f.app (op ⦋0⦌) x)) (he : e.edge = pointFibreProduct.edge c) :
    (∀ (y : X _⦋0⦌) (d : Edge v' (f.app (op ⦋0⦌) y)), ∃ g : Edge x y,
      homMk e.toTruncated ≫ homMk (g.map f).toTruncated = homMk d.toTruncated) ∧
    ∀ (y : X _⦋0⦌) (g g' : Edge x y),
      homMk e.toTruncated ≫ homMk (g.map f).toTruncated =
        homMk e.toTruncated ≫ homMk (g'.map f).toTruncated →
      homMk g.toTruncated = homMk g'.toTruncated := by
  subst hv hx
  exact pointFibreProduct.universal_of_isStronglyInitial f hc e he

namespace DerivedGeometry.SupportConditions

variable {k : Type u} [Field k] [CharZero k]

namespace StrictLevels

variable {Φ' : nerve (ULiftHom.{u + 1} (CommAlgCat.{u} k)) ⊗ Δ[1] ⟶ animatedAlgebras k}
  {W : Prestack k} [Quasicategory W.points] {A : CommAlgCat.{u} k} {z : W.points _⦋0⦌}
  (S : StrictLevels Φ' W A z)

/-- The algebras of components of the levels. -/
abbrev algebras : SmallIndex.{u} ⥤ CommAlgCat.{u} k := componentAlgebras (S.L ≫ W.proj)

include S in
omit [CharZero k] in
/-- The levels of a smooth point are smooth points. -/
theorem isSmoothPoint (hz : Prestack.IsSmoothPoint W z) (T : SmallIndex.{u}) :
    Prestack.IsSmoothPoint W (S.L.app (op ⦋0⦌) (nerveEquiv.symm T)) := by
  obtain ⟨c, hc, hL, -⟩ := S.tuple T
  have := (AsSmall.down.obj T).2
  exact hL ▸ Prestack.isSmoothPoint_levels hz _ c hc

include S in
omit [CharZero k] in
/-- The levels of a smooth point are flat over it. -/
theorem flat_map (hz : Prestack.IsSmoothPoint W z) {T : SmallIndex.{u}} (θ : singleton ⟶ T) :
    (S.algebras.map θ).hom.toRingHom.Flat := by
  obtain ⟨c, hc, -, hω⟩ := S.tuple T
  obtain ⟨ω, hω⟩ := hω θ
  exact flat_componentAlgebras_map hz θ hc ω hω

end StrictLevels

variable {X V U : Prestack k} [Quasicategory X.points] [Quasicategory V.points]
  [Quasicategory U.points] {f : V ⟶ X} {s : X ⟶ V} {g : U ⟶ V}
  {h : X.points ⊗ Δ[1] ⟶ X.points} {h₀ : ι₀ ≫ h = Prestack.Hom.points (s ≫ f)}
  {h₁ : ι₁ ≫ h = 𝟙 X.points} {m : ℕ} {K : Fin m → Prestack.KoszulChart f s g}

/-- The levels of the points of a datum of a product of charts, the natural maps of their algebras
and the dg points of the fibre product that they give. -/
structure ProductLevels
    (Φ' : nerve (ULiftHom.{u + 1} (CommAlgCat.{u} k)) ⊗ Δ[1] ⟶ animatedAlgebras k)
    (D : Prestack.ProductDatum h₀ h₁ K) where
  /-- the levels of the point of `X` -/
  lX : StrictLevels Φ' X D.A D.x
  /-- the levels of the point of `V` -/
  lV : StrictLevels Φ' V D.B D.v
  /-- the levels of the point of `U` -/
  lU : StrictLevels Φ' U D.C D.w
  /-- the map of `f` -/
  sigma : lX.algebras ⟶ lV.algebras
  /-- the map of `s` -/
  eps : lV.algebras ⟶ lX.algebras
  /-- the map of `g` -/
  gamma : lV.algebras ⟶ lU.algebras
  section_eps : sigma ≫ eps = 𝟙 _
  sigma_one : sigma.app singleton ≫ lV.iso.hom = lX.iso.hom ≫ D.sigma
  eps_one : eps.app singleton ≫ lX.iso.hom = lV.iso.hom ≫ D.eps
  gamma_one : gamma.app singleton ≫ lU.iso.hom = lV.iso.hom ≫ D.gamma
  transformation_sigma : ∃ (H : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ X.points) (u₀ : ι₀ ≫ H = lX.L)
    (u₁ : ι₁ ≫ H = lV.L ≫ Prestack.Hom.points f),
    homMk ((component H u₀ u₁ onePoint).ofEq lX.L_one
      (congrArg ((Prestack.Hom.points f).app (op ⦋0⦌)) lV.L_one)).toTruncated =
        homMk D.a.toTruncated ∧
    InfinityCat.nerveHomotopy (Functor.whiskerRight sigma ULiftHom.up.{u, u + 1, u + 1}) =
      H ≫ X.proj ≫ liftedPiZero k
  transformation_eps : ∃ (H : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ V.points) (u₀ : ι₀ ≫ H = lV.L)
    (u₁ : ι₁ ≫ H = lX.L ≫ Prestack.Hom.points s),
    homMk ((component H u₀ u₁ onePoint).ofEq lV.L_one
      (congrArg ((Prestack.Hom.points s).app (op ⦋0⦌)) lX.L_one)).toTruncated =
        homMk D.e.toTruncated ∧
    InfinityCat.nerveHomotopy (Functor.whiskerRight eps ULiftHom.up.{u, u + 1, u + 1}) =
      H ≫ V.proj ≫ liftedPiZero k
  transformation_gamma : ∃ (H : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ V.points) (u₀ : ι₀ ≫ H = lV.L)
    (u₁ : ι₁ ≫ H = lU.L ≫ Prestack.Hom.points g),
    homMk ((component H u₀ u₁ onePoint).ofEq lV.L_one
      (congrArg ((Prestack.Hom.points g).app (op ⦋0⦌)) lU.L_one)).toTruncated =
        homMk D.c.toTruncated ∧
    InfinityCat.nerveHomotopy (Functor.whiskerRight gamma ULiftHom.up.{u, u + 1, u + 1}) =
      H ≫ V.proj ≫ liftedPiZero k
  transport_eps : TransportsTo V.proj (InfinityCat.nerveHomotopy
    (Functor.whiskerRight eps ULiftHom.up.{u, u + 1, u + 1}) ≫ discretePoints k) lV.pts
      (lX.pts ≫ Prestack.Hom.points s)
  transport_gamma : TransportsTo V.proj (InfinityCat.nerveHomotopy
    (Functor.whiskerRight gamma ULiftHom.up.{u, u + 1, u + 1}) ≫ discretePoints k) lV.pts
      (lU.pts ≫ Prestack.Hom.points g)
  /-- the dg points of the fibre product -/
  y : nerve SmallIndex.{u} ⟶ (Prestack.dgPoints (Prestack.fibreProduct s g) : SSet.{u + 1})
  y_algebra : y ≫ Prestack.dgPoints.algebra _ = CoherentNerve.nerveToCoherent
    ((levelDiagram eps gamma ⋙ semifreeResolutionMaps k) ⋙ algebraConstantForms k)
  transport_fst : TransportsTo X.proj (InfinityCat.nerveHomotopy
    (Functor.whiskerRight (fromBaseNat sigma eps gamma) (modelFunctor k)) ≫ modelPoints k)
      lX.modelPts (y ≫ (Prestack.dgPoints _).ι ≫ fst _ _ ≫
        Prestack.Hom.points (Prestack.fibreProduct.fst s g))
  square : ∃ (Hb : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ U.points) (u₀ : ι₀ ≫ Hb = lU.modelPts)
    (u₁ : ι₁ ≫ Hb = y ≫ (Prestack.dgPoints _).ι ≫ fst _ _ ≫
      Prestack.Hom.points (Prestack.fibreProduct.snd s g)),
    Hb ≫ U.proj = InfinityCat.nerveHomotopy
      (Functor.whiskerRight (fromTargetNat eps gamma) (modelFunctor k)) ≫ modelPoints k ∧
    ∀ j, IsLevelSquarePoint gamma section_eps s g j
      (x := lX.modelPts.app _ (nerveEquiv.symm j)) (w := lU.modelPts.app _ (nerveEquiv.symm j))
      (lV.modelPts.app _ (nerveEquiv.symm j))
      ((y ≫ (Prestack.dgPoints _).ι ≫ fst _ _).app _ (nerveEquiv.symm j))
      (componentEdge Hb u₀ u₁ (nerveEquiv.symm j))

omit [CharZero k] [Quasicategory X.points] [Quasicategory V.points] [Quasicategory U.points] in
/-- Squares with the inverses of isomorphisms commute with the isomorphisms. -/
theorem comp_hom_eq_of_comp_inv_eq {P P' Q Q' : CommAlgCat.{u} k} (i : P ≅ P') (j : Q ≅ Q')
    {a : P ⟶ Q} {b : P' ⟶ Q'} (h : b ≫ j.inv = i.inv ≫ a) : a ≫ j.hom = i.hom ≫ b := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

omit [CharZero k] in
/-- The edge at one point of a transport along a comparison. -/
theorem exists_modelEdge_one
    {Φ' : nerve (ULiftHom.{u + 1} (CommAlgCat.{u} k)) ⊗ Δ[1] ⟶ animatedAlgebras k}
    {W : Prestack k} {F : SmallIndex.{u} ⥤ CommAlgCat.{u} k}
    {p p' : nerve SmallIndex.{u} ⟶ W.points}
    (ht : TransportsTo W.proj (nerveMap (F ⋙ ULiftHom.up.{u, u + 1, u + 1}) ▷ Δ[1] ≫ Φ') p p') :
    ∃ me : Edge (p.app (op ⦋0⦌) onePoint) (p'.app (op ⦋0⦌) onePoint),
      W.proj.app _ me.edge = SSet.yonedaEquiv
          (lift (SSet.const (nerveEquiv.symm (ULiftHom.objUp (F.obj singleton)))) (𝟙 Δ[1]) ≫ Φ') ∧
        ∃ (H : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ W.points) (u₀ : ι₀ ≫ H = p) (u₁ : ι₁ ≫ H = p'),
          H ≫ W.proj = nerveMap (F ⋙ ULiftHom.up.{u, u + 1, u + 1}) ▷ Δ[1] ≫ Φ' ∧
            component H u₀ u₁ onePoint = me := by
  obtain ⟨H, u₀, u₁, hH⟩ := ht.exists_lift W.property
  have hone : (nerveMap (F ⋙ ULiftHom.up.{u, u + 1, u + 1})).app (op ⦋0⦌) onePoint =
      nerveEquiv.symm (ULiftHom.objUp (F.obj singleton)) :=
    ComposableArrows.ext₀ rfl
  refine ⟨component H u₀ u₁ onePoint, ?_, H, u₀, u₁, hH, rfl⟩
  have e₁ := (SSet.yonedaEquiv_comp
    (lift (SSet.const onePoint) (𝟙 Δ[1]) ≫ H) W.proj).symm
  refine e₁.trans ?_
  rw [Category.assoc, hH]
  exact (yonedaEquiv_component_whiskerRight
    (nerveMap (F ⋙ ULiftHom.up.{u, u + 1, u + 1})) Φ' onePoint).trans
    (congrArg (fun a => SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ Φ')) hone)

omit [CharZero k] in
/-- The map at one point of a transformation is that of an edge in the class of its component. -/
theorem sends_one {W : Prestack k} [Quasicategory W.points]
    (H : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ W.points) {L L' : nerve SmallIndex.{u} ⟶ W.points}
    (u₀ : ι₀ ≫ H = L) (u₁ : ι₁ ≫ H = L') {θ θ' : nerve SmallIndex.{u} ⟶ animatedAlgebras k}
    (η : componentAlgebras θ ⟶ componentAlgebras θ')
    (hn : InfinityCat.nerveHomotopy (Functor.whiskerRight η ULiftHom.up.{u, u + 1, u + 1}) =
      H ≫ W.proj ≫ liftedPiZero k)
    (e : Edge (L.app (op ⦋0⦌) onePoint) (L'.app (op ⦋0⦌) onePoint))
    (he : homMk (component H u₀ u₁ onePoint).toTruncated = homMk e.toTruncated) :
    Sends e (η.app singleton) :=
  (sends_component u₀ u₁ hn singleton).of_homMk_eq he

/-- **The levels of a product of charts exist.** -/
theorem exists_productLevels
    (Φ' : nerve (ULiftHom.{u + 1} (CommAlgCat.{u} k)) ⊗ Δ[1] ⟶ animatedAlgebras k)
    (hΦ'₀ : ι₀ ≫ Φ' = discretePoints k)
    (hΦ'₁ : ι₁ ≫ Φ' = nerveMap (ULiftHom.down ⋙ discreteModelFunctor k) ≫ modelPoints k)
    (hh : h ≫ X.proj = fst _ _ ≫ X.proj) (D : Prestack.ProductDatum h₀ h₁ K) :
    Nonempty (ProductLevels Φ' D) := by
  obtain ⟨Φ, hΦ₀, hΦ₁, hΦ⟩ := exists_piZeroReflection k
  obtain ⟨LX, hLX, hX, tupX⟩ := tuplePower.exists_isLevelDiagram D.x fun T =>
    X.exists_isStronglyInitial_tuple D.smooth_x T
  obtain ⟨LV, hLV, hV, tupV⟩ := tuplePower.exists_isLevelDiagram D.v fun T =>
    V.exists_isStronglyInitial_tuple D.smooth_v T
  obtain ⟨LU, hLU, hU, tupU⟩ := tuplePower.exists_isLevelDiagram D.w fun T =>
    U.exists_isStronglyInitial_tuple D.smooth_w T
  have trunc : ∀ {W : Prestack k} {z : W.points _⦋0⦌} {A : CommAlgCat.{u} k}
      (_ : Prestack.IsSmoothPoint W z) (_ : W.proj.app (op ⦋0⦌) z = discreteVertex A)
      {L : nerve SmallIndex.{u} ⟶ W.points},
      (∀ T : SmallIndex.{u}, ∃ c : ((W.pointPowers z).obj
        (op (AsSmall.down.obj T).1)) _⦋0⦌, IsStronglyInitial c ∧
          ((tuplePower.image _).app (op (AsSmall.down.obj T).1)).app _ c =
            L.app (op ⦋0⦌) (nerveEquiv.symm T)) →
      ∀ t, animatedAlgebras.IsTruncated 0 ((L ≫ W.proj).app _ t) := by
    intro W z A hz hzA L hL t
    obtain ⟨T, rfl⟩ := nerveEquiv.symm.surjective t
    obtain ⟨c, hc, hcL⟩ := hL T
    have := (AsSmall.down.obj T).2
    exact (congrArg (fun y => animatedAlgebras.IsTruncated 0 (W.proj.app (op ⦋0⦌) y)) hcL).mp
      (Prestack.isTruncated_tuple hz (hzA.symm ▸ isTruncated_discreteVertex A) _ c hc)
  have tX := trunc D.smooth_x D.x_proj fun T => let ⟨c, hc, hcL, _⟩ := tupX T; ⟨c, hc, hcL⟩
  have tV := trunc D.smooth_v D.v_proj fun T => let ⟨c, hc, hcL, _⟩ := tupV T; ⟨c, hc, hcL⟩
  have tU := trunc D.smooth_w D.w_proj fun T => let ⟨c, hc, hcL, _⟩ := tupU T; ⟨c, hc, hcL⟩
  let a := D.a.ofEq hLX.symm (congrArg ((Prestack.Hom.points f).app (op ⦋0⦌)) hLV.symm)
  let e := D.e.ofEq hLV.symm (congrArg ((Prestack.Hom.points s).app (op ⦋0⦌)) hLX.symm)
  let c := D.c.ofEq hLV.symm (congrArg ((Prestack.Hom.points g).app (op ⦋0⦌)) hLU.symm)
  have hae : homMk a.toTruncated ≫ homMk (e.map (Prestack.Hom.points f)).toTruncated ≫
      homMk (component h h₀ h₁ (LX.app (op ⦋0⦌) onePoint)).toTruncated = 𝟙 _ := by
    have key : ∀ {x x' : X.points _⦋0⦌} {v v' : V.points _⦋0⦌} (hx : x = x') (hv : v = v')
        (A : Edge x ((Prestack.Hom.points f).app _ v))
        (E : Edge v ((Prestack.Hom.points s).app _ x)),
        Prestack.IsSectionPair s f h₀ h₁ A E →
          Prestack.IsSectionPair s f h₀ h₁
            (A.ofEq hx (congrArg ((Prestack.Hom.points f).app (op ⦋0⦌)) hv))
            (E.ofEq hv (congrArg ((Prestack.Hom.points s).app (op ⦋0⦌)) hx)) := by
      rintro x _ v _ rfl rfl A E h
      exact h
    exact key hLX.symm hLV.symm D.a D.e D.isSectionPair
  obtain ⟨σ, ε, γ, x, v, w, hσε, hxp, hvp, hwp, tx, tv, tw, hvx, hvw, ⟨Hσ, σ₀, σ₁, hσ, hσn⟩,
    ⟨Hε, ε₀, ε₁, hε, hεn⟩, ⟨Hγ, γ₀, γ₁, hγ, hγn⟩⟩ :=
    exists_levelsOfPoints s f g LU h h₀ h₁ hh a e c Φ hX hV hae hΦ₀ hΦ₁ tX tV tU
  obtain ⟨iX, eX, rX, hX₁, hiX, hX₂⟩ :=
    exists_edge_of_transportsTo Φ hΦ₀ hΦ₁ hΦ hLX D.x_proj tX hxp tx
  obtain ⟨iV, eV, rV, hV₁, hiV, hV₂⟩ :=
    exists_edge_of_transportsTo Φ hΦ₀ hΦ₁ hΦ hLV D.v_proj tV hvp tv
  obtain ⟨iU, eU, rU, hU₁, hiU, hU₂⟩ :=
    exists_edge_of_transportsTo Φ hΦ₀ hΦ₁ hΦ hLU D.w_proj tU hwp tw
  obtain ⟨y, x', v', w', hy, hx', hv', hw', hy₁, hy₂⟩ :=
    exists_levelPoints_discreteSquare γ hσε s g Φ' hΦ'₀ hΦ'₁ x hxp v hvp w hwp hvx hvw
  obtain ⟨mX, hmX, hmX'⟩ := exists_modelEdge_one hx'
  obtain ⟨mV, hmV, hmV'⟩ := exists_modelEdge_one hv'
  obtain ⟨mU, hmU, hmU'⟩ := exists_modelEdge_one hw'
  have hsa : Sends D.a (σ.app singleton) := Sends.of_ofEq D.a hLX.symm
    (congrArg ((Prestack.Hom.points f).app (op ⦋0⦌)) hLV.symm)
    (sends_one (W := X) Hσ σ₀ σ₁ σ hσn a hσ)
  have hse : Sends D.e (ε.app singleton) := Sends.of_ofEq D.e hLV.symm
    (congrArg ((Prestack.Hom.points s).app (op ⦋0⦌)) hLX.symm)
    (sends_one (W := V) Hε ε₀ ε₁ ε hεn e hε)
  have hsc : Sends D.c (γ.app singleton) := Sends.of_ofEq D.c hLV.symm
    (congrArg ((Prestack.Hom.points g).app (op ⦋0⦌)) hLU.symm)
    (sends_one (W := V) Hγ γ₀ γ₁ γ hγn c hγ)
  have ea : σ.app singleton ≫ iV.hom = iX.hom ≫ D.sigma := comp_hom_eq_of_comp_inv_eq iX iV
    ((congrArg (D.sigma ≫ ·) hiV).trans
      ((reflection_naturality (W := X) Φ hΦ₀ hΦ₁ D.a D.a_over hsa rX rV).trans
        (congrArg (· ≫ σ.app singleton) hiX.symm)))
  have ee : ε.app singleton ≫ iX.hom = iV.hom ≫ D.eps := comp_hom_eq_of_comp_inv_eq iV iX
    ((congrArg (D.eps ≫ ·) hiX).trans
      ((reflection_naturality (W := V) Φ hΦ₀ hΦ₁ D.e D.e_over hse rV rX).trans
        (congrArg (· ≫ ε.app singleton) hiV.symm)))
  have ec : γ.app singleton ≫ iU.hom = iV.hom ≫ D.gamma := comp_hom_eq_of_comp_inv_eq iV iU
    ((congrArg (D.gamma ≫ ·) hiU).trans
      ((reflection_naturality (W := V) Φ hΦ₀ hΦ₁ D.c D.c_over hsc rV rU).trans
        (congrArg (· ≫ γ.app singleton) hiV.symm)))
  have moved : ∀ {Y : SSet.{u + 1}} [Quasicategory Y] {p q p' q' : Y _⦋0⦌} (hp : p = p')
      (hq : q = q') (E : Edge p q) (E' : Edge p' q'),
      homMk E.toTruncated = homMk (E'.ofEq hp.symm hq.symm).toTruncated →
      homMk (E.ofEq hp hq).toTruncated = homMk E'.toTruncated := by
    rintro Y _ p q _ _ rfl rfl E E' h
    exact h
  exact ⟨{
    lX := ⟨LX, hLX, hX, tupX, tX, x, hxp, iX, eX, hX₁, hX₂, x', hx', mX, hmX, hmX'⟩
    lV := ⟨LV, hLV, hV, tupV, tV, v, hvp, iV, eV, hV₁, hV₂, v', hv', mV, hmV, hmV'⟩
    lU := ⟨LU, hLU, hU, tupU, tU, w, hwp, iU, eU, hU₁, hU₂, w', hw', mU, hmU, hmU'⟩
    sigma := σ, eps := ε, gamma := γ, section_eps := hσε
    sigma_one := ea, eps_one := ee, gamma_one := ec
    transformation_sigma := ⟨Hσ, σ₀, σ₁, moved _ _ _ D.a hσ, hσn⟩
    transformation_eps := ⟨Hε, ε₀, ε₁, moved _ _ _ D.e hε, hεn⟩
    transformation_gamma := ⟨Hγ, γ₀, γ₁, moved _ _ _ D.c hγ, hγn⟩
    transport_eps := hvx, transport_gamma := hvw
    y := y, y_algebra := hy, transport_fst := hy₁, square := hy₂ }⟩

namespace ProductLevels

variable {Φ' : nerve (ULiftHom.{u + 1} (CommAlgCat.{u} k)) ⊗ Δ[1] ⟶ animatedAlgebras k}
  {D : Prestack.ProductDatum h₀ h₁ K} (P : ProductLevels Φ' D)

include P in
/-- **The map of the section is a pushout** along each map from one point. -/
theorem isPushout_eps {T : SmallIndex.{u}} (θ : singleton ⟶ T) :
    IsPushout (P.eps.app singleton) (P.lV.algebras.map θ) (P.lX.algebras.map θ)
      (P.eps.app T) := by
  obtain ⟨H, u₀, u₁, hH, hn⟩ := P.transformation_eps
  obtain ⟨q, hq, hqx, hqe⟩ := D.exists_initial
  let e := component H u₀ u₁ onePoint
  let e' := D.e.ofEq P.lV.L_one.symm
    (congrArg ((Prestack.Hom.points s).app (op ⦋0⦌)) P.lX.L_one.symm)
  obtain ⟨hex, huniq⟩ := pointFibreProduct.universal_of_eq (Prestack.Hom.points s) P.lV.L_one hq
    (hqx.trans P.lX.L_one.symm) e' hqe.symm
  have moved : ∀ {Y : SSet.{u + 1}} [Quasicategory Y] {p q p' q' : Y _⦋0⦌} (hp : p = p')
      (hq : q = q') (E : Edge p q) (E' : Edge p' q'),
      homMk (E.ofEq hp hq).toTruncated = homMk E'.toTruncated →
      homMk E.toTruncated = homMk (E'.ofEq hp.symm hq.symm).toTruncated := by
    rintro Y _ p q _ _ rfl rfl E E' h
    exact h
  exact isPushout_componentAlgebras s P.lX.isLevel P.lV.isLevel e' hex huniq θ u₀ u₁
    (moved _ _ e D.e hH) hn

include P in
/-- The natural map of the section is surjective. -/
theorem surjective_eps (T : SmallIndex.{u}) : Function.Surjective (P.eps.app T).hom := fun a =>
  ⟨(P.sigma.app T).hom a,
    congrArg (fun m : P.lX.algebras.obj T ⟶ P.lX.algebras.obj T => m.hom a)
      (NatTrans.congr_app P.section_eps T)⟩

include P in
/-- **The kernels of the section generate each other.** -/
theorem ker_eps {S T : SmallIndex.{u}} (φ : S ⟶ T) :
    RingHom.ker (P.eps.app T).hom =
      (RingHom.ker (P.eps.app S).hom).map (P.lV.algebras.map φ).hom := by
  obtain ⟨t⟩ := (AsSmall.down.obj S).2
  let θ : singleton ⟶ S :=
    AsSmall.up.map (ObjectProperty.homMk (FintypeCat.homMk fun _ : PUnit.{1} => t))
  rw [ker_eq_map_of_isPushout (P.isPushout_eps θ) (P.surjective_eps _),
    ker_eq_map_of_isPushout (P.isPushout_eps (θ ≫ φ)) (P.surjective_eps _), Ideal.map_mapₐ,
    Functor.map_comp]
  rfl

include P in
/-- **The edges to the charts**, over the maps of the levels at one point. -/
theorem exists_chartEdges (i : Fin m) :
    ∃ (fA : P.lX.algebras.obj singleton ⟶ (K i).A) (fB : P.lV.algebras.obj singleton ⟶ (K i).B)
      (fC : P.lU.algebras.obj singleton ⟶ (K i).C)
      (ex : Edge (P.lX.pts.app (op ⦋0⦌) onePoint) (K i).x)
      (ev : Edge (P.lV.pts.app (op ⦋0⦌) onePoint) (K i).v)
      (ew : Edge (P.lU.pts.app (op ⦋0⦌) onePoint) (K i).w),
      fA = P.lX.iso.hom ≫ D.projA i ∧ fB = P.lV.iso.hom ≫ D.projB i ∧
      fC = P.lU.iso.hom ≫ D.projC i ∧
      (∀ b, (K i).eps.hom (fB.hom b) = fA.hom ((P.eps.app singleton).hom b)) ∧
      (∀ b, (K i).gamma.hom (fB.hom b) = fC.hom ((P.gamma.app singleton).hom b)) ∧
      (∀ a, (K i).sigma.hom (fA.hom a) = fB.hom ((P.sigma.app singleton).hom a)) ∧
      X.proj.app _ ex.edge = (discreteEdge fA).edge ∧
      V.proj.app _ ev.edge = (discreteEdge fB).edge ∧
      U.proj.app _ ew.edge = (discreteEdge fC).edge ∧
      homMk ex.toTruncated = homMk P.lX.edge.toTruncated ≫ homMk (D.edgeX i).toTruncated ∧
      homMk ev.toTruncated = homMk P.lV.edge.toTruncated ≫ homMk (D.edgeV i).toTruncated ∧
      homMk ew.toTruncated = homMk P.lU.edge.toTruncated ≫ homMk (D.edgeW i).toTruncated := by
  have comp : ∀ {W : Prestack k} [Quasicategory W.points] {x y z : DiscretePoint W.proj}
      (a : Edge x.pt y.pt) (b : Edge y.pt z.pt) {φ : x.R ⟶ y.R} {ψ : y.R ⟶ z.R},
      W.proj.app _ a.edge = (discreteEdge φ).edge →
      W.proj.app _ b.edge = (discreteEdge ψ).edge →
      ∃ c : Edge x.pt z.pt, W.proj.app _ c.edge = (discreteEdge (φ ≫ ψ)).edge ∧
        homMk c.toTruncated = homMk a.toTruncated ≫ homMk b.toTruncated := by
    intro W _ x y z a b φ ψ ha hb
    obtain ⟨c₀, hc₀⟩ := TwoCells.exists_homMk_eq
      (homMk (V := (truncation 2).obj W.points) a.toTruncated ≫ homMk b.toTruncated)
    obtain ⟨c, hc, hcc⟩ := DiscretePoint.exists_edge_over_homMk (x := x) (y := z) W.property c₀
    refine ⟨c, hc.trans (congrArg (fun φ => (discreteEdge φ).edge) ?_), hcc.trans hc₀⟩
    exact (DiscretePoint.hom_eq_of_comp_eq (x := x) (y := y) (z := z) hc₀.symm).symm.trans
      (congrArg₂ (· ≫ ·) (DiscretePoint.hom_eq_of_edge ha) (DiscretePoint.hom_eq_of_edge hb))
  obtain ⟨ex, hex, hex'⟩ := comp (x := ⟨_, _, proj_app_eq_discreteVertex P.lX.pts_proj singleton⟩)
    (y := ⟨_, _, D.x_proj⟩) (z := ⟨_, _, (K i).x_proj⟩) P.lX.edge (D.edgeX i) P.lX.edge_over
    (D.edgeX_over i)
  obtain ⟨ev, hev, hev'⟩ := comp (x := ⟨_, _, proj_app_eq_discreteVertex P.lV.pts_proj singleton⟩)
    (y := ⟨_, _, D.v_proj⟩) (z := ⟨_, _, (K i).v_proj⟩) P.lV.edge (D.edgeV i) P.lV.edge_over
    (D.edgeV_over i)
  obtain ⟨ew, hew, hew'⟩ := comp (x := ⟨_, _, proj_app_eq_discreteVertex P.lU.pts_proj singleton⟩)
    (y := ⟨_, _, D.w_proj⟩) (z := ⟨_, _, (K i).w_proj⟩) P.lU.edge (D.edgeW i) P.lU.edge_over
    (D.edgeW_over i)
  refine ⟨_, _, _, ex, ev, ew, rfl, rfl, rfl, fun b => ?_, fun b => ?_, fun a => ?_, hex, hev,
    hew, hex', hev', hew'⟩
  · refine congrArg (fun f : P.lV.algebras.obj singleton ⟶ (K i).A => f.hom b)
      (?_ : (P.lV.iso.hom ≫ D.projB i) ≫ (K i).eps =
        P.eps.app singleton ≫ P.lX.iso.hom ≫ D.projA i)
    rw [Category.assoc, ← D.eps_proj, ← reassoc_of% P.eps_one]
  · refine congrArg (fun f : P.lV.algebras.obj singleton ⟶ (K i).C => f.hom b)
      (?_ : (P.lV.iso.hom ≫ D.projB i) ≫ (K i).gamma =
        P.gamma.app singleton ≫ P.lU.iso.hom ≫ D.projC i)
    rw [Category.assoc, ← D.gamma_proj, ← reassoc_of% P.gamma_one]
  · refine congrArg (fun f : P.lX.algebras.obj singleton ⟶ (K i).B => f.hom a)
      (?_ : (P.lX.iso.hom ≫ D.projA i) ≫ (K i).sigma =
        P.sigma.app singleton ≫ P.lV.iso.hom ≫ D.projB i)
    rw [Category.assoc, ← D.sigma_proj, ← reassoc_of% P.sigma_one]

include P in
/-- The map of `s` inverts that of `f` at one point. -/
theorem eps_sigma_one_apply : ∀ a, (P.eps.app singleton).hom ((P.sigma.app singleton).hom a) = a :=
  fun a => congrArg
    (fun m : P.lX.algebras.obj singleton ⟶ P.lX.algebras.obj singleton => m.hom a)
    (NatTrans.congr_app P.section_eps singleton)

include P in
/-- The dg algebra at each object is the model of the level algebra. -/
theorem algebra_y (j : SmallIndex.{u}) :
    (Prestack.dgPoints.algebra _).app (op ⦋0⦌) (P.y.app _ (nerveEquiv.symm j)) =
      algebraVertex ⟨semifreeResolution (levelAlgebra k (P.eps.app j).hom (P.gamma.app j).hom),
        isSemifree_semifreeResolution _⟩ :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app P.y_algebra (op ⦋0⦌))
    (nerveEquiv.symm j)).trans
    (congrArg (fun y => CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 0 ⋙ y))
      (ComposableArrows.ext₀ (F := nerveEquiv.symm j ⋙
        (levelDiagram P.eps P.gamma ⋙ semifreeResolutionMaps k) ⋙ algebraConstantForms k)
        (G := nerveEquiv.symm ((semifreeResolutionMaps k).obj
          ((levelDiagram P.eps P.gamma).obj j))) rfl))

end ProductLevels

end DerivedGeometry.SupportConditions
