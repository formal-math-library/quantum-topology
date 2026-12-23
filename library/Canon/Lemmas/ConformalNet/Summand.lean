import Canon.Lemmas.ConformalNet.Centre
import Canon.Lemmas.ConformalNet.Coercions
import Canon.Lemmas.VonNeumann.CentralCorner.SpatialTensor
import Canon.Lemmas.VonNeumann.CentralCorner.StandardForm

/-!
# The summand of a net at a compatible family of central projections

Central projections `p I` of the algebras of a net that every embedding carries into each other
cut out a net, of the corners at `p I`. It is conformal when the net is.

## Main results

* `ConformalNet.Net.CentralFamily`: compatible families of central projections.
* `ConformalNet.Net.CentralFamily.summand`: the net of corners, with `projection` onto it.
* `ConformalNet.Net.CentralFamily.isConformal_summand`: it is conformal.
-/

open Filter Topology Set VonNeumannAlgebra
open scoped InnerProductSpace

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace Net

variable {A : Net} {I J K D : Interval}

variable (A) in
/-- A family of central projections, one in each algebra of a net, that all maps respect. -/
structure CentralFamily where
  /-- The projection in the algebra of an interval. -/
  proj : ∀ I, (A.alg I).Elements
  /-- It is central. -/
  commute : ∀ (I) x, Commute (proj I) x
  /-- It is a projection. -/
  isStarProjection : ∀ I, IsStarProjection (proj I)
  /-- The maps respect the family. -/
  map_proj : ∀ {I J : Interval} (f : Interval.Emb I J), A.map f (proj I) = proj J

namespace CentralFamily

variable (P : CentralFamily A)

/-- The projection lies in the centre algebra. -/
theorem proj_mem_centreAlgebra (I : Interval) :
    (P.proj I : (A.alg I).space →L[ℂ] (A.alg I).space) ∈ centreAlgebra (A.alg I).alg :=
  A.mem_centreAlgebra_of_commute (P.commute I)

/-- The projection is an orthogonal projection. -/
theorem isStarProjection_coe (I : Interval) :
    IsStarProjection (P.proj I : (A.alg I).space →L[ℂ] (A.alg I).space) :=
  ⟨congrArg Subtype.val (P.isStarProjection I).isIdempotentElem.eq,
    congrArg Subtype.val (P.isStarProjection I).isSelfAdjoint.star_eq⟩

/-- The algebra of the summand on an interval. -/
def summandAlg (I : Interval) : VonNeumannAlgCat.{0} where
  space := fixedSpace (P.proj I : (A.alg I).space →L[ℂ] (A.alg I).space)
  alg := centralCorner (P.proj_mem_centreAlgebra I)

/-- The projection onto the summand. -/
def projection (I : Interval) : (A.alg I).Elements →⋆ₐ[ℂ] (P.summandAlg I).Elements :=
  cornerMap (P.proj_mem_centreAlgebra I)

/-- The extension by zero from the summand. -/
def extend (I : Interval) : (P.summandAlg I).Elements →ₗ[ℂ] (A.alg I).Elements :=
  cornerExtend (P.proj_mem_centreAlgebra I) (P.isStarProjection_coe I)

/-- The projection undoes the extension. -/
@[simp]
theorem projection_extend (y : (P.summandAlg I).Elements) :
    P.projection I (P.extend I y) = y :=
  cornerMap_cornerExtend _ _ y

/-- The extension of a projected element is its product with the projection. -/
theorem extend_projection (x : (A.alg I).Elements) :
    P.extend I (P.projection I x) = x * P.proj I :=
  Subtype.ext (cornerExtend_cornerMap _ _ x)

/-- The projection is onto. -/
theorem projection_surjective (I : Interval) : Function.Surjective (P.projection I) :=
  fun y => ⟨_, P.projection_extend y⟩

/-- The projection sends the family to the identities. -/
@[simp]
theorem projection_proj (I : Interval) : P.projection I (P.proj I) = 1 :=
  cornerMap_centralElement (P.proj_mem_centreAlgebra I) (P.isStarProjection_coe I)

/-- The maps of the net preserve multiplication by the family. -/
theorem map_mul_proj (f : Interval.Emb I J) (x : (A.alg I).Elements) :
    A.map f (x * P.proj I) = A.map f x * P.proj J := by
  by_cases hf : f.IsPreserving
  · rw [A.map_mul f hf, P.map_proj]
  · rw [A.map_mul_rev f hf, P.map_proj]
    exact (P.commute J _).eq

/-- The map of an embedding on the summand. -/
def summandMap (f : Interval.Emb I J) :
    (P.summandAlg I).Elements →ₗ[ℂ] (P.summandAlg J).Elements where
  toFun y := P.projection J (A.map f (P.extend I y))
  map_add' x y := by rw [map_add, map_add, map_add]
  map_smul' c x := by rw [map_smul, map_smul, map_smul]; rfl

/-- The projections commute with the maps. -/
theorem summandMap_projection (f : Interval.Emb I J) (x : (A.alg I).Elements) :
    P.summandMap f (P.projection I x) = P.projection J (A.map f x) := by
  show P.projection J (A.map f (P.extend I (P.projection I x))) = _
  rw [extend_projection, map_mul_proj, _root_.map_mul, projection_proj, mul_one]

/-- The maps of the summand are injective. -/
theorem summandMap_injective (f : Interval.Emb I J) : Function.Injective (P.summandMap f) := by
  intro x y h
  obtain ⟨x, rfl⟩ := P.projection_surjective I x
  obtain ⟨y, rfl⟩ := P.projection_surjective I y
  rw [summandMap_projection, summandMap_projection] at h
  have h2 := congrArg (P.extend J) h
  rw [extend_projection, extend_projection, ← map_mul_proj, ← map_mul_proj] at h2
  have h3 := congrArg (P.projection I) (A.map_injective f h2)
  rwa [_root_.map_mul, _root_.map_mul, projection_proj, mul_one, mul_one] at h3

/-- The maps of the summand are normal. -/
theorem isNormalMap_summandMap (f : Interval.Emb I J) :
    IsNormalMap fun x => ((P.summandMap f x : (P.summandAlg J).Elements) :
      (P.summandAlg J).space →L[ℂ] (P.summandAlg J).space) :=
  (isNormalMap_cornerMap (P.proj_mem_centreAlgebra J)).comp_map
    ((A.map_normal f).comp_map
      (isNormalMap_cornerExtend (P.proj_mem_centreAlgebra I) (P.isStarProjection_coe I)))

/-- **The summand of a net at a compatible family of central projections.** -/
def summand : Net where
  alg := P.summandAlg
  map := P.summandMap
  map_one {I J} f := by
    rw [← _root_.map_one (P.projection I), summandMap_projection, A.map_one, _root_.map_one]
  map_star {I J} f x := by
    obtain ⟨x, rfl⟩ := P.projection_surjective I x
    rw [← StarHomClass.map_star (P.projection I), summandMap_projection, summandMap_projection,
      A.map_star,
      StarHomClass.map_star (P.projection J)]
  map_mul {I J} f hf x y := by
    obtain ⟨x, rfl⟩ := P.projection_surjective I x
    obtain ⟨y, rfl⟩ := P.projection_surjective I y
    simp only [← _root_.map_mul, summandMap_projection, A.map_mul f hf]
  map_mul_rev {I J} f hf x y := by
    obtain ⟨x, rfl⟩ := P.projection_surjective I x
    obtain ⟨y, rfl⟩ := P.projection_surjective I y
    simp only [← _root_.map_mul, summandMap_projection, A.map_mul_rev f hf]
  map_normal := P.isNormalMap_summandMap
  map_injective := P.summandMap_injective
  map_id I x := by
    obtain ⟨x, rfl⟩ := P.projection_surjective I x
    rw [summandMap_projection, A.map_id]
  map_comp {I J K} g f x := by
    obtain ⟨x, rfl⟩ := P.projection_surjective I x
    rw [summandMap_projection, summandMap_projection, summandMap_projection, A.map_comp]

/-- The projections are natural. -/
theorem summand_map_projection (f : Interval.Emb I J) (x : (A.alg I).Elements) :
    P.summand.map f (P.projection I x) = P.projection J (A.map f x) :=
  P.summandMap_projection f x

/-- The summand inherits continuity. -/
theorem continuous_summand (hA : A.IsConformal) (f : ℕ → Interval.Emb I J) (g : Interval.Emb I J)
    (hfg : Interval.Emb.TendstoSmooth f g) (ξ η : (P.summand.alg J).space) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : (P.summand.alg I).Elements, ‖x.1‖ ≤ 1 →
      ‖⟪ξ, (P.summand.map (f n) x).1 η⟫_ℂ - ⟪ξ, (P.summand.map g x).1 η⟫_ℂ‖ ≤ ε := by
  filter_upwards [hA.continuous f g hfg ξ.1 η.1 ε hε] with n hn x hx
  exact hn (P.extend I x)
    ((norm_cornerExtend_le (P.proj_mem_centreAlgebra I) (P.isStarProjection_coe I) x).trans hx)

/-- The algebras of two covering subintervals generate. -/
theorem isGeneratedBy_summand (hA : A.IsConformal) (f : Interval.Emb I K) (g : Interval.Emb J K)
    (hcov : f.range ∪ g.range = K.carrier) :
    (P.summand.alg K).alg.IsGeneratedBy
      (Set.range (fun x => (P.summand.map f x).1) ∪
        Set.range fun y => (P.summand.map g y).1) := by
  have h := isGeneratedBy_centralCorner (P.proj_mem_centreAlgebra K) (P.isStarProjection_coe K)
    (hA.strongAdditivity f g hcov)
  refine ⟨?_, fun Q hQ => h.2 fun T hT => ?_⟩
  · rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact (P.summand.map f x).2
    · exact (P.summand.map g y).2
  · obtain ⟨w, hw, rfl⟩ := hT
    refine hQ ?_
    rcases hw with ⟨x, hx⟩ | ⟨y, hy⟩
    · refine Or.inl ⟨P.projection I x, ?_⟩
      show (P.summand.map f (P.projection I x)).1 = _
      rw [summand_map_projection, show A.map f x = w from Subtype.ext hx]
      rfl
    · refine Or.inr ⟨P.projection J y, ?_⟩
      show (P.summand.map g (P.projection J y)).1 = _
      rw [summand_map_projection, show A.map g y = w from Subtype.ext hy]
      rfl

/-- The summand inherits the split property. -/
theorem split_summand (hA : A.IsConformal) (f : Interval.Emb I K) (g : Interval.Emb J K)
    (hf : f.IsPreserving) (hg : g.IsPreserving) (hd : Disjoint f.range g.range) :
    ∃ Φ : NormalStarAlgHom (spatialTensor (P.summand.alg I).alg (P.summand.alg J).alg)
        (P.summand.alg K).alg,
      (∀ x, Φ (leftFactor _ x) = P.summand.map f x) ∧
        ∀ y, Φ (rightFactor _ y) = P.summand.map g y := by
  obtain ⟨Φ, hl, hr⟩ := hA.split f g hf hg hd
  obtain ⟨Ψ, hΨl, hΨr⟩ := exists_normalStarAlgHom_centralCorner
    (P.proj_mem_centreAlgebra I) (P.isStarProjection_coe I)
    (P.proj_mem_centreAlgebra J) (P.isStarProjection_coe J)
    (P.proj_mem_centreAlgebra K) (P.isStarProjection_coe K) Φ
    ((hl _).trans (P.map_proj f)) ((hr _).trans (P.map_proj g))
  refine ⟨Ψ, fun x => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := P.projection_surjective I x
    rw [summand_map_projection, ← hl x]
    exact hΨl x
  · obtain ⟨y, rfl⟩ := P.projection_surjective J y
    rw [summand_map_projection, ← hr y]
    exact hΨr y

/-- The actions on the standard form of a summand extend to the double. -/
theorem extendsToDouble_summand (j : Interval.Emb J I) (σ τ : Interval.Emb J D)
    (h : A.ExtendsToDouble (A.alg I) (A.map j) σ τ) :
    P.summand.ExtendsToDouble (P.summand.alg I) (P.summand.map j) σ τ := by
  obtain ⟨S, Φ, hΦ, hσ, hτ⟩ := h
  have hz := P.proj_mem_centreAlgebra I
  have hp := P.isStarProjection_coe I
  have hΦD : Φ (centralElement (P.proj_mem_centreAlgebra D)) = S.rep (centralElement hz) := by
    show Φ (P.proj D) = S.rep (P.proj I)
    rw [← P.map_proj σ, hσ, P.map_proj]
  refine ⟨S.centralCorner hz hp,
    cornerRep (P.proj_mem_centreAlgebra D) (P.isStarProjection_coe D) Φ hΦD,
    isNormalMap_cornerRep _ _ Φ hΦD hΦ, fun x => ?_, fun x => ?_⟩
  · obtain ⟨x, rfl⟩ := P.projection_surjective J x
    rw [summand_map_projection, summand_map_projection]
    refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
    show Φ (P.extend D (P.projection D (A.map σ x))) v.1 =
      S.rep (P.extend I (P.projection I (A.map j x))) v.1
    rw [extend_projection, ← map_mul_proj, hσ, map_mul_proj, extend_projection]
  · obtain ⟨x, rfl⟩ := P.projection_surjective J x
    rw [summand_map_projection, summand_map_projection]
    refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
    show Φ (P.extend D (P.projection D (A.map τ x))) v.1 =
      (S.right (P.extend I (P.projection I (A.map j x)))).unop v.1
    rw [extend_projection, ← map_mul_proj, hτ, map_mul_proj, extend_projection]

/-- **The summand of a conformal net is conformal.** -/
theorem isConformal_summand (hA : A.IsConformal) : P.summand.IsConformal where
  separable I := by
    have := hA.separable I
    exact (TopologicalSpace.IsSeparable.of_separableSpace _).separableSpace
  continuous f g hfg ξ η ε hε := P.continuous_summand hA f g hfg ξ η hε
  locality {I J K} f g h x y := by
    obtain ⟨x, rfl⟩ := P.projection_surjective I x
    obtain ⟨y, rfl⟩ := P.projection_surjective J y
    rw [summand_map_projection, summand_map_projection]
    exact ((_root_.map_mul (P.projection K) _ _).symm.trans
      (congrArg (P.projection K) (hA.locality f g h x y))).trans (_root_.map_mul _ _ _)
  strongAdditivity := P.isGeneratedBy_summand hA
  split := P.split_summand hA
  innerCovariance {I} f hf hfix := by
    obtain ⟨u, hu, h⟩ := hA.innerCovariance f hf hfix
    refine ⟨P.projection I u, Unitary.map_mem (P.projection I) hu, fun x => ?_⟩
    obtain ⟨x, rfl⟩ := P.projection_surjective I x
    rw [summand_map_projection, h, _root_.map_mul, _root_.map_mul, StarHomClass.map_star]
    rfl
  vacuumSectorLo I {m} h h' := P.extendsToDouble_summand _ _ _ (hA.vacuumSectorLo I h h')
  vacuumSectorHi I {m} h h' := P.extendsToDouble_summand _ _ _ (hA.vacuumSectorHi I h h')

end CentralFamily

end Net

end ConformalNet
