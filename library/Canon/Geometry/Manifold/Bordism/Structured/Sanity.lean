import Canon.Geometry.Manifold.Bordism.Haloed.Witnesses.Annulus
import Canon.Geometry.Manifold.Bordism.Haloed.Witnesses.Square
import Canon.Geometry.Manifold.Bordism.Structured
import Canon.Geometry.Manifold.Bordism.Structured.Witnesses.Empty
import Canon.Geometry.Manifold.Bordism.Structured.Witnesses.Surface
import Canon.Lemmas.Bordism.GaugeBundleStack
import Canon.Lemmas.Bordism.HalationGermOpen

/-!
# Tests for structured bordisms

* Isomorphisms of structured 1-bordisms respect the structures of the ends: two intervals with
  bundles are isomorphic exactly when the parallel transports from end to end are the same.
* An automorphism of a structured 1-bordism is the identity near its ends, and on the bundles over
  them. One that is the composite of two others acts on the bundles by the product.
* An automorphism of the bundle of an interval may act by any element of a group over the midpoint.
  For these automorphisms being a composite means being the product.
* An interval is a cylinder over the point which stacked on itself gives itself exactly when its
  bundle is not twisted, and so is an annulus over the circle.
* Every isomorphism of structured 1-bordisms is an inclusion.
* There is a 2-bordism between two intervals exactly when their bundles have the same parallel
  transport.
* Two squares stacked are a square, and transports multiply when 2-bordisms are stacked.
* Two squares side by side are a square. A gluing side by side keeps the identifications at the top
  and at the bottom: gluing the empty 2-bordism to an annulus gives the same annulus and no other.
* The transport of the mapping cylinder of an isomorphism `p` is given by the action of `p` on the
  bundles. An annulus is the mapping cylinder of an automorphism of the bundle of the circle exactly
  when it is twisted accordingly.
* Gluing the empty 2-bordism to an annulus gives every other annulus as well when the gluing of the
  circles at the top may turn the bundle. These annuli are isomorphic over automorphisms of the
  circles, as the unit law of a topological structure says, but not relative to the circles.
* Only the empty manifold has a map to the empty space. The cylinder over an empty manifold stacked
  on itself gives itself.
-/

namespace AdditionalLemmas.FlatBundle

universe v u

open Set Topology Manifold CategoryTheory Module TopologicalSpace Opposite
open SmoothManifoldCat CoorientedHalation
open scoped ContDiff

noncomputable section

variable {G : Type} [Group G]

/-- A cylinder is a side of 2-bordisms, whose ends are turned by the turn of the cylinder. -/
instance {n : ℕ}
    {F : Pseudofunctor (LocallyDiscrete (ManifoldWithInclusions.{0} (n + 2))ᵒᵖ) Cat.{v, u}}
    {A : FHaloedObject F} : Coe A.CylinderOn A.Side where
  coe c :=
    { halo := A.halo
      fStructure := A.fStructure
      turn := .refl _
      turnRestriction := .refl _
      cylinder := c }

section Stack

variable {n : ℕ} {A B : FHaloedObject (n := n) (bundles G (n + 2))} {V W U : FHaloedBordism A B}
  {cA : A.Side} {cB : B.Side}

/-- The transport of the bundle of a 2-bordism from a point of its first 1-bordism to a point of its
last. -/
def transport (S : V.TwoBordism W cA cB) (x : V.W.M) (y : W.W.M) : G :=
  (clutch S.restrictsV x)⁻¹ * clutch S.restrictsW y

/-- When two connected 2-bordisms with trivial bundles are stacked, their transports multiply. -/
theorem transport_mul {α : V.TwoBordism W cA cB} {β : W.TwoBordism U cA cB}
    {T : V.TwoBordism U cA cB} [PathConnectedSpace α.S.M] [PathConnectedSpace β.S.M]
    (hα : α.fStructure.s = trivial G _) (hβ : β.fStructure.s = trivial G _)
    (hT : T.fStructure.s = trivial G _) (h : α.IsVerticalGluing β T) (x : V.W.M) (y : W.W.M)
    (z : U.W.M) : transport T x z = transport α x y * transport β y z := by
  obtain ⟨j₁, j₂, χ₁, χ₂, r₁, r₂, -, -, -, -, -, -, -, -, -, hW, hV, hU, -⟩ := h
  have e₁ := clutch_eq_mul hV x
  have e₂ := clutch_eq_mul hU z
  have e₃ := clutch_mul_eq hW y
  have c₁ : clutch r₁ (α.gV x) = clutch r₁ (α.gW y) :=
    clutch_eq_of_joined r₁ hα hT (PathConnectedSpace.joined _ _)
  have c₂ : clutch r₂ (β.gV y) = clutch r₂ (β.gW z) :=
    clutch_eq_of_joined r₂ hβ hT (PathConnectedSpace.joined _ _)
  rw [transport, transport, transport, e₁, e₂, c₁, ← c₂, mul_inv_rev, mul_assoc, mul_assoc,
    mul_left_cancel_iff, inv_mul_eq_iff_eq_mul, ← mul_assoc, e₃, mul_assoc,
    mul_inv_cancel_left]

/-- The trivial bundle of a connected cylinder is not twisted if two such cylinders stacked are one.
-/
theorem transport_cylinderOn {c : V.CylinderOn cA cB} [PathConnectedSpace c.bord.S.M]
    [h : Fact (c.bord.IsVerticalGluing c.bord c.bord)]
    (hc : c.bord.fStructure.s = trivial G _) (x : V.W.M) : transport c.bord x x = 1 :=
  mul_eq_left.1 (transport_mul hc hc hc h.out x x x).symm

/-- The transport of a mapping cylinder of `p` is that of the cylinder followed by the inverse of
the action of `p` on the bundles. -/
theorem transport_of_isMappingCylinder {S : V.TwoBordism W cA cB} {c : V.CylinderOn cA cB}
    {p : V.Iso W} [PathConnectedSpace c.bord.S.M]
    [Fact (c.bord.IsVerticalGluing c.bord c.bord)] (hc : c.bord.fStructure.s = trivial G _)
    (hS : S.fStructure.s = trivial G _) (h : S.IsMappingCylinder c p) (x : V.W.M) :
    transport S x (p.toDiffeo x) = (clutch p.restriction x)⁻¹ := by
  obtain ⟨i⟩ := h
  have hV := clutch_mul_eq i.restrictsV_comm x
  have hW := clutch_mul_eq i.restrictsW_comm x
  have hi : clutch i.restriction (c.bord.gV x) = clutch i.restriction (c.bord.gW x) :=
    clutch_eq_of_joined i.restriction hc hS (PathConnectedSpace.joined _ _)
  have h₁ := transport_cylinderOn hc x
  have h₂ : clutch (FHaloedBordism.Iso.refl V).restriction x = 1 := rfl
  rw [transport, inv_mul_eq_one] at h₁
  rw [h₂, mul_one, h₁, hi, hW] at hV
  exact (congrArg (fun g => g⁻¹ * _) hV.symm).trans (by rw [mul_inv_rev, inv_mul_cancel_right])

end Stack

/-- A map of halos which fixes the halation of one end near it fixes the points near that end. -/
theorem eventually_eq_of_isComp {n : ℕ} {A : HaloedObject n} {W : SmoothManifoldCat}
    {h : W.HaloPair n} {i : A.X.M → W.M} {φ : W.M → W.M} {j : A.halo.Hom h i} {H : h.Hom h φ}
    (hH : j.IsComp H j) (a : A.X.M) : ∀ᶠ x in 𝓝 (i a), φ x = x := by
  obtain ⟨-, ⟨O, hO, hH⟩, -⟩ := hH
  have ha : A.halo.low.emb.toFun a ∈ j.low.nbhd.1 := j.low.nbhd.2.1 ⟨a, rfl⟩
  have hN : (Subtype.val ⁻¹' O : Set j.low.nbhd.1) ∈ 𝓝 ⟨A.halo.low.emb.toFun a, ha⟩ :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (mem_nhdsSet_iff_forall.1 hO _ ⟨a, rfl⟩)
  have he : IsSmoothEmbedding A.halo.low.Y.I h.low.Y.I ∞
    (j.low.toEmb.toFun : j.low.nbhd.1 → h.low.Y.M) := j.low.toEmb.isSmoothEmbedding
  rw [he.isEmbedding.isInducing.nhds_eq_comap, Filter.mem_comap] at hN
  obtain ⟨N, hN, hNO⟩ := hN
  rw [j.low.apply_emb a] at hN
  have hc : ContinuousAt h.low.emb.toFun (i a) :=
    h.low.emb.isSmoothEmbedding.isEmbedding.continuous.continuousAt
  filter_upwards [hc.preimage_mem_nhds
    (Filter.inter_mem hN (j.low.range_mem_nhds h.low.dim_eq a))] with x ⟨hx, y, hy⟩
  have h₁ := hH y (hNO (by rw [mem_preimage, hy]; exact hx)) y.2
    (by rw [hy]; exact H.low.nbhd.2.1 ⟨x, rfl⟩) (j.low.nbhd.2.2 y.2) ⟨⟩ y.2
  have h₂ : H.low.toEmb.toFun ⟨h.low.emb.toFun x, H.low.nbhd.2.1 ⟨x, rfl⟩⟩ = h.low.emb.toFun x :=
    (congrArg H.low.toEmb.toFun (Subtype.ext hy.symm)).trans (h₁.trans hy)
  exact h.low.emb.isSmoothEmbedding.isEmbedding.injective ((H.low.apply_emb x).symm.trans h₂)

/-- An automorphism of a 1-bordism with `F`-structure is the identity near the two ends. -/
theorem exists_nhdsSet_toDiffeo_eq {n : ℕ}
    {F : Pseudofunctor (LocallyDiscrete (ManifoldWithInclusions.{0} (n + 2))ᵒᵖ) Cat.{v, u}}
    {A B : FHaloedObject F} {V : FHaloedBordism A B} (p : V.Iso V) :
    ∃ O ∈ 𝓝ˢ (range V.inclIn ∪ range V.inclOut), ∀ x ∈ O, p.toDiffeo x = x := by
  refine ⟨{x | p.toDiffeo x = x}, mem_nhdsSet_iff_forall.2 ?_, fun _ hx => hx⟩
  rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
  · exact eventually_eq_of_isComp p.idIn_comm a
  · exact eventually_eq_of_isComp p.idOut_comm b

section Automorphism

variable {G : Type} [Group G] {n : ℕ} {A B : FHaloedObject (n := n) (bundles G (n + 2))}
  {V V' V'' : FHaloedBordism A B}

/-- An automorphism of a 1-bordism with a flat bundle fixes the bundle over the in-end. -/
theorem clutch_restriction_inclIn (p : V.Iso V) (a : A.X.M) :
    clutch p.restriction (V.inclIn a) = 1 :=
  mul_eq_right.1 (clutch_eq_mul p.restrictsIn_comm a).symm

/-- An automorphism of a 1-bordism with a flat bundle fixes the bundle over the out-end. -/
theorem clutch_restriction_inclOut (p : V.Iso V) (b : B.X.M) :
    clutch p.restriction (V.inclOut b) = 1 :=
  mul_eq_right.1 (clutch_eq_mul p.restrictsOut_comm b).symm

/-- An isomorphism that is `p` followed by `q` acts on the bundles by the product. -/
theorem clutch_of_isComp {p : V.Iso V'} {q : V'.Iso V''} {r : V.Iso V''} (h : p.IsComp q r)
    (x : V.W.M) : clutch r.restriction x = clutch q.restriction (p.toDiffeo x) *
      clutch p.restriction x :=
  clutch_eq_mul h.2 x

end Automorphism

end

end AdditionalLemmas.FlatBundle

section

open Set Topology Manifold CategoryTheory TopologicalSpace Opposite
open SmoothManifoldCat CoorientedHalation HaloedBordism.PointInterval
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas.GaugeArc

open Gauge

section Value

variable {G : Type} [Group G] {d : ℕ} {X₀ X₁ X₂ : SmoothManifoldCat} {h₀ : X₀.CoorientedHalation d}
  {h₁ : X₁.CoorientedHalation d} {h₂ : X₂.CoorientedHalation d} {φ : X₀.M → X₁.M}
  {ψ : X₁.M → X₂.M} {θ : X₀.M → X₂.M} {ρ : h₀.FStructure (bundles G d)}
  {σ : h₁.FStructure (bundles G d)} {τ : h₂.FStructure (bundles G d)}
  {g : h₀.Germ h₁.Y (h₁.emb.toFun ∘ φ)} {g' : h₁.Germ h₂.Y (h₂.emb.toFun ∘ ψ)}
  {g'' : h₀.Germ h₂.Y (h₂.emb.toFun ∘ θ)}

/-- On a smaller manifold an identification of bundles acts as before. -/
theorem value_pull (r : ρ.Restriction σ g) {U : ManifoldWithInclusions.{0} d} (k : U ⟶ r.U)
    (u : U) : value (r.pull k).hom u = value r.iso.hom (ManifoldWithInclusions.Hom.toFun k u) := by
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (value_mapComp'_inv r.j k rfl σ.s u)
    (value_map k r.iso.hom u)) (value_mapComp'_hom r.i k rfl ρ.s u)).trans ?_
  exact (mul_one _).trans (one_mul _)

/-- Two identifications of bundles after each other act by the product. -/
theorem value_compOver (s : ρ.Restriction σ g) (r : σ.Restriction τ g')
    {U : ManifoldWithInclusions.{0} d} (k₁ : U ⟶ s.U) (k₂ : U ⟶ r.U) (e : k₁ ≫ s.j = k₂ ≫ r.i)
    (u : U) : value (s.compOver r k₁ k₂ e).hom u =
      value r.iso.hom (ManifoldWithInclusions.Hom.toFun k₂ u) *
        value s.iso.hom (ManifoldWithInclusions.Hom.toFun k₁ u) := by
  have he : ((bundles G d).map (k₁ ≫ s.j).op.toLoc).toFunctor.obj σ.s =
      ((bundles G d).map (k₂ ≫ r.i).op.toLoc).toFunctor.obj σ.s := by rw [e]
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (value_pull r k₂ u) (value_eqToHom he u))
    (value_pull s k₁ u)).trans ?_
  exact congrArg (· * _) (mul_one _)

/-- An identification is the composite of two others exactly when their products agree on a
neighbourhood. -/
theorem compOver_eq_iff (s : ρ.Restriction σ g) (r : σ.Restriction τ g') (t : ρ.Restriction τ g'')
    {U : ManifoldWithInclusions.{0} d} (k₁ : U ⟶ s.U) (k₂ : U ⟶ r.U) (k₃ : U ⟶ t.U)
    (e : k₁ ≫ s.j = k₂ ≫ r.i)
    (eρ : ((bundles G d).map (k₁ ≫ s.i).op.toLoc).toFunctor.obj ρ.s =
      ((bundles G d).map (k₃ ≫ t.i).op.toLoc).toFunctor.obj ρ.s)
    (eτ : ((bundles G d).map (k₂ ≫ r.j).op.toLoc).toFunctor.obj τ.s =
      ((bundles G d).map (k₃ ≫ t.j).op.toLoc).toFunctor.obj τ.s) :
    s.compOver r k₁ k₂ e ≪≫ eqToIso eτ = eqToIso eρ ≪≫ t.pull k₃ ↔
      ∀ u : U, value r.iso.hom (ManifoldWithInclusions.Hom.toFun k₂ u) *
        value s.iso.hom (ManifoldWithInclusions.Hom.toFun k₁ u) =
          value t.iso.hom (ManifoldWithInclusions.Hom.toFun k₃ u) := by
  have h₁ (u : U) : value (s.compOver r k₁ k₂ e ≪≫ eqToIso eτ).hom u =
      value r.iso.hom (ManifoldWithInclusions.Hom.toFun k₂ u) *
        value s.iso.hom (ManifoldWithInclusions.Hom.toFun k₁ u) :=
    (congrArg₂ (· * ·) (value_eqToHom eτ u) (value_compOver s r k₁ k₂ e u)).trans (one_mul _)
  have h₂ (u : U) : value (eqToIso eρ ≪≫ t.pull k₃).hom u =
      value t.iso.hom (ManifoldWithInclusions.Hom.toFun k₃ u) :=
    (congrArg₂ (· * ·) (value_pull t k₃ u) (value_eqToHom eρ u)).trans (mul_one _)
  exact ⟨fun h u => (h₁ u).symm.trans ((congrArg (fun f => value f.hom u) h).trans (h₂ u)),
    fun h => Iso.ext (hom_ext fun u => (h₁ u).trans ((h u).trans (h₂ u).symm))⟩

end Value

/-- The plane. -/
abbrev plane : ManifoldWithInclusions.{0} (0 + 2) :=
  ⟨EuclideanSpace ℝ (Fin 2)⟩

/-- The coordinates of the plane (extended by the zero space). -/
def planeEquiv : ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 0)) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp only [Module.finrank_prod, Module.finrank_self, Nat.reduceAdd, finrank_euclideanSpace,
      Fintype.card_fin, add_zero])

/-- The point of the plane at `x` on the first axis. -/
def onAxis (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planeEquiv ((x, 0), 0)

/-- Points on the axis are determined by their coordinate. -/
theorem onAxis_injective : Function.Injective onAxis := fun _ _ h =>
  congrArg (fun z => z.1.1) (planeEquiv.injective h)

/-- The translation of the plane by `v`. -/
def translate (v : EuclideanSpace ℝ (Fin 2)) : plane ⟶ plane :=
  let e : Diffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∞ :=
    { toEquiv := Equiv.addRight v
      contMDiff_toFun := contMDiff_iff_contDiff.2 (by
        change ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) => x + v); fun_prop)
      contMDiff_invFun := contMDiff_iff_contDiff.2 (by
        change ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) => x - v); fun_prop) }
  (⟨e, e.toHomeomorph.isOpenEmbedding, e.isLocalDiffeomorph⟩ : ManifoldWithInclusions.Hom _ _)

variable (G : Type) [Group G]

/-- The trivial `G`-bundle on the halation of the point. -/
def pointStructure : pointHalo.top.FStructure (bundles G (0 + 2)) where
  M := plane
  s := trivial G plane
  toFun p := planeEquiv (pointTopEmb.toFun p, 0) + 0
  germ := ⟨topNbhd pointTopEmb, affineGerm planeEquiv 0, fun _ => rfl⟩

/-- The point with the trivial `G`-bundle. -/
def bundlePoint : FHaloedObject (n := 0) (bundles G (0 + 2)) where
  toHaloedObject := point
  fStructure := pointStructure G

/-- The trivial `G`-bundle on the halation of the interval. -/
def intervalStructure : intervalHalo.top.FStructure (bundles G (0 + 2)) where
  M := plane
  s := trivial G plane
  toFun z := planeEquiv (intervalTopEmb.toFun z, 0) + 0
  germ := ⟨topNbhd intervalTopEmb, affineGerm planeEquiv 0, fun _ => rfl⟩

/-- The bundle of the interval is that of the point at its end `c`. -/
def endRestriction (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    (pointStructure G).Restriction (intervalStructure G) (endHom c hc).top where
  U := plane
  i := 𝟙 _
  j := translate (onAxis c)
  range_subset := fun x _ => ⟨x, rfl⟩
  germ_comm := by
    intro u y _ _ _ hu
    change u = planeEquiv ((y : ℝ × ℝ), 0) + 0 at hu
    change u + planeEquiv (((c, 0) : ℝ × ℝ), 0) = planeEquiv
      (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 0)) ((y : ℝ × ℝ), 0) +
        (c, 0), 0) + 0
    rw [hu, ContinuousLinearEquiv.prodUnique_apply, add_zero, add_zero, ← map_add]
    exact congrArg planeEquiv (Prod.ext rfl (Subsingleton.elim _ _))
  iso := auto 1

/-- The interval with the trivial bundle. -/
def arc : FHaloedBordism (bundlePoint G) (bundlePoint G) where
  toHaloedBordism := interval
  fStructure := intervalStructure G
  restrictsIn := endRestriction G 0 _
  restrictsOut := endRestriction G 1 _

variable {G}

open Classical in
/-- The automorphism of the trivial bundle on the plane that acts by `g` at the point `1 / 2` of the
first axis and by `1` elsewhere. -/
def spin (g : G) : trivial G plane ≅ trivial G plane :=
  auto (fun x : plane => if x = onAxis 2⁻¹ then g else 1)

/-- The automorphism of the interval that acts by `g` on the bundle over the midpoint and by `1`
over all other points. -/
def spinRestriction (g : G) :
    (intervalStructure G).Restriction (φ := id) (intervalStructure G)
      (Germ.refl intervalHalo.top) :=
  { FStructure.Restriction.refl (intervalStructure G) with iso := spin g }

/-- Away from the midpoint `spin g` acts by `1`. -/
theorem value_spin_of_ne (g : G) {x : plane} (hx : x ≠ onAxis 2⁻¹) : value (spin g).hom x = 1 :=
  if_neg hx

/-- At the midpoint `spin g` acts by `g`. -/
theorem value_spin (g : G) : value (spin g).hom (onAxis 2⁻¹) = g :=
  if_pos rfl

/-- Near an end of the interval `spinRestriction g` is the identity. -/
theorem endRestriction_factors (g : G) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hc' : c ≠ 2⁻¹) :
    (endRestriction G c hc).Factors (spinRestriction g) (endRestriction G c hc) := by
  let O : Opens plane := ⟨{x | x + onAxis c ≠ onAxis 2⁻¹},
    isOpen_ne_fun (continuous_id.add continuous_const) continuous_const⟩
  refine ⟨ManifoldWithInclusions.ofOpens plane O, ManifoldWithInclusions.ofOpensHom plane O,
    ManifoldWithInclusions.ofOpensHom plane O ≫ translate (onAxis c),
    ManifoldWithInclusions.ofOpensHom plane O, rfl, rfl, rfl, ?_,
    (compOver_eq_iff _ _ _ _ _ _ _ _ _).2 fun u => ?_⟩
  · rintro _ ⟨x, rfl⟩
    have hx : pointTopEmb.toFun x = 0 := by
      change ContinuousLinearEquiv.uniqueProd ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 0)) (x, 0) + 0 = 0
      rw [ContinuousLinearEquiv.uniqueProd_apply, add_zero]
    refine ⟨⟨planeEquiv (pointTopEmb.toFun x, 0) + 0, fun h => hc' (onAxis_injective ?_)⟩, rfl⟩
    rw [← h, hx, add_zero]
    exact ((congrArg (· + onAxis c) (map_zero planeEquiv)).trans (zero_add _)).symm
  · exact congrArg (· * (1 : G)) (value_spin_of_ne g u.2) |>.trans (one_mul _)

/-- The automorphism `spinRestriction g` of the interval, over the identity. -/
def aut (g : G) : (arc G).Iso (arc G) where
  toDiffeo := .refl _ _ _
  hom := .refl _
  preservesCoorientation := HaloPair.Hom.preservesCoorientation_refl _
  idIn_comm := HaloPair.Hom.isComp_refl _
  idOut_comm := HaloPair.Hom.isComp_refl _
  restriction := spinRestriction g
  restrictsIn_comm := endRestriction_factors g _ (by norm_num)
  restrictsOut_comm := endRestriction_factors g _ (by norm_num)

/-- The automorphism by `k` is that by `g` followed by that by `h` exactly when `k = h * g`: the
isomorphisms of the bundles have to compose as well. -/
theorem isComp_aut_iff {g h k : G} : (aut g).IsComp (aut h) (aut k) ↔ k = h * g := by
  constructor
  · rintro ⟨-, U, k₁, k₂, k₃, e, eρ, eτ, hU, H⟩
    obtain ⟨u, hu⟩ := hU ⟨(⟨2⁻¹, by norm_num⟩ : Icc (0 : ℝ) 1), rfl⟩
    have h₁ : ManifoldWithInclusions.Hom.toFun k₁ u = onAxis 2⁻¹ :=
      hu.trans (add_zero (onAxis 2⁻¹))
    have h₂ : ManifoldWithInclusions.Hom.toFun k₂ u = onAxis 2⁻¹ :=
      (congrFun (congrArg ManifoldWithInclusions.Hom.toFun e) u).symm.trans h₁
    have h₃ : ManifoldWithInclusions.Hom.toFun k₃ u = onAxis 2⁻¹ :=
      (congrFun (congrArg ManifoldWithInclusions.Hom.toFun eρ) u).symm.trans h₁
    have H' : value (spin h).hom (ManifoldWithInclusions.Hom.toFun k₂ u) *
        value (spin g).hom (ManifoldWithInclusions.Hom.toFun k₁ u) =
          value (spin k).hom (ManifoldWithInclusions.Hom.toFun k₃ u) :=
      (compOver_eq_iff _ _ _ _ _ _ _ _ _).1 H u
    rwa [h₁, h₂, h₃, value_spin, value_spin, value_spin, eq_comm] at H'
  · rintro rfl
    refine ⟨HaloPair.Hom.isComp_refl _, plane, 𝟙 _, 𝟙 _, 𝟙 _, rfl, rfl, rfl, fun x _ => ⟨x, rfl⟩,
      (compOver_eq_iff _ _ _ _ _ _ _ _ _).2 fun u => ?_⟩
    change value (spin h).hom u * value (spin g).hom u = value (spin (h * g)).hom u
    by_cases hu : u = onAxis 2⁻¹
    · rw [hu, value_spin, value_spin, value_spin]
    · rw [value_spin_of_ne h hu, value_spin_of_ne g hu, value_spin_of_ne (h * g) hu, one_mul]

end AdditionalLemmas.GaugeArc

end

end

section

open CategoryTheory Opposite Set Manifold TopologicalSpace SmoothManifoldCat HaloedObject
open SmoothManifoldCat.CoorientedHalation HaloedBordism.PointInterval HaloedBordism.IdSquare
open AdditionalLemmas.IntervalSqueeze AdditionalLemmas.FlatBundle AdditionalLemmas.HaloedSquare
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas.StructuredBordism

variable {G : Type} [Group G]

/-- The ends of the interval are joined by a path. -/
theorem joined_interval : Joined i₀ i₁ := ⟨⟨⟨id, continuous_id⟩, rfl, rfl⟩⟩

/-- The point with the trivial flat `G`-bundle on its halation `ℝ²`. -/
def bundlePoint (G : Type) [Group G] : FHaloedObject (n := 0) (bundles G 2) where
  toHaloedObject := point
  fStructure := plane.bundle G pointTopEmb _ _

/-- The interval with the trivial flat `G`-bundle, its fibres over the ends identified with that of
the point by the elements `a` and `b` of `G`. -/
def arc (a b : G) : FHaloedBordism (bundlePoint G) (bundlePoint G) where
  toHaloedBordism := interval
  fStructure := plane.bundle G intervalTopEmb _ _
  restrictsIn := plane.along (endHom 0 _).top (shift (0, 0)) (endHom_top_apply 0 _) a
  restrictsOut := plane.along (endHom 1 _).top (shift (1, 0)) (endHom_top_apply 1 _) b

/-- Two arcs whose bundles have the same parallel transport are isomorphic. -/
def arcIso {a b a' b' : G} (h : a⁻¹ * b = a'⁻¹ * b') : (arc a b).Iso (arc a' b') where
  toDiffeo := .refl _ _ _
  hom := .refl _
  preservesCoorientation := HaloPair.Hom.preservesCoorientation_refl _
  idIn_comm := HaloPair.Hom.isComp_refl _
  idOut_comm := HaloPair.Hom.isComp_refl _
  restriction := plane.along (Germ.refl _) (.refl _ _ _) (fun _ _ => rfl) (a' * a⁻¹)
  restrictsIn_comm := plane.factors_along _ _ _ (endHom_top_apply 0 _) (fun _ _ => rfl)
    (endHom_top_apply 0 _) ⊤ (subset_univ _) (fun _ _ => rfl) (inv_mul_cancel_right a' a)
  restrictsOut_comm := plane.factors_along _ _ _ (endHom_top_apply 1 _) (fun _ _ => rfl)
    (endHom_top_apply 1 _) ⊤ (subset_univ _) (fun _ _ => rfl)
    (by rw [mul_assoc, h, mul_inv_cancel_left])

/-- Two intervals with trivial bundles, whose fibres over the ends are identified with that of the
point by `a`, `b` and by `a'`, `b'`, are isomorphic exactly when the bundles have the same parallel
transport from end to end: an isomorphism respects the structures of the ends. -/
theorem nonempty_iso_arc_iff {a b a' b' : G} :
    Nonempty ((arc a b).Iso (arc a' b')) ↔ a⁻¹ * b = a'⁻¹ * b' := by
  constructor
  · rintro ⟨p⟩
    have ha : a' = clutch p.restriction i₀ * a :=
      clutch_eq_mul p.restrictsIn_comm (0 : EuclideanSpace ℝ (Fin 0))
    have hb : b' = clutch p.restriction i₁ * b :=
      clutch_eq_mul p.restrictsOut_comm (0 : EuclideanSpace ℝ (Fin 0))
    rw [← clutch_eq_of_joined p.restriction rfl rfl joined_interval] at hb
    generalize clutch p.restriction i₀ = k at ha hb
    rw [ha, hb]
    group
  · exact fun h => ⟨arcIso h⟩

/-- Two arcs glued at a point: the elements of `G` at the common point have to agree in the glued
bundle. -/
def glueArcs {a b b' c p q : G} (u v : G) (h : u * b = v * b') (hp : u * a = p) (hq : v * c = q) :
    (arc a b).Gluing (arc b' c) (arc p q) where
  fst := halfMap 0
  snd := halfMap 2⁻¹
  fstHom := halfHom 0 zero_mem
  sndHom := halfHom 2⁻¹ half_mem
  isHaloGluing := isHaloGluing_interval
  fstRestriction := plane.along (halfHom 0 zero_mem).top (planeMap 0) (halfHom_top_apply 0 _) u
  sndRestriction := plane.along (halfHom 2⁻¹ half_mem).top (planeMap 2⁻¹) (halfHom_top_apply _ _) v
  agreeOn := plane.agreeOn_along (endHom 1 _).top (endHom 0 _).top (halfHom 0 zero_mem).top
    (halfHom 2⁻¹ half_mem).top (endHom_top_apply 1 _) (endHom_top_apply 0 _)
    (halfHom_top_apply 0 _) (halfHom_top_apply _ _) strip range_subset_strip (fun y hy => by
      have hy' := abs_lt.1 (show |y.1| < 8⁻¹ from hy)
      refine Prod.ext ?_ rfl
      change squeeze (y.1 + 1) + 0 = squeeze (y.1 + 0) + 2⁻¹
      rw [squeeze_of_ge (by linarith), squeeze_of_le (by linarith)]
      norm_num
      ring) h
  restrictsIn_comm := plane.factors_along (endHom 0 _).top (halfHom 0 zero_mem).top (endHom 0 _).top
    (endHom_top_apply 0 _) (halfHom_top_apply 0 _) (endHom_top_apply 0 _) strip range_subset_strip
    (fun y hy => by
      have hy' := abs_lt.1 (show |y.1| < 8⁻¹ from hy)
      refine Prod.ext ?_ rfl
      change squeeze (y.1 + 0) + 0 = y.1 + 0
      rw [squeeze_of_le (by linarith), add_zero]) hp
  restrictsOut_comm := plane.factors_along (endHom 1 _).top (halfHom 2⁻¹ half_mem).top
    (endHom 1 _).top (endHom_top_apply 1 _) (halfHom_top_apply _ _) (endHom_top_apply 1 _) strip
    range_subset_strip (fun y hy => by
      have hy' := abs_lt.1 (show |y.1| < 8⁻¹ from hy)
      refine Prod.ext ?_ rfl
      change squeeze (y.1 + 1) + 2⁻¹ = y.1 + 1
      rw [squeeze_of_ge (by linarith), sub_add_cancel]) hq

/-- The interval with the untwisted bundle is a cylinder over the point. -/
def pointCylinder (G : Type) [Group G] : (bundlePoint G).CylinderOn where
  bord := arc 1 1
  cyl := HaloTwist.intervalProduct
  isCylinderAlong := HaloTwist.isCylinderAlong_interval
  restricts_slice t := ⟨endHom t t.2, ⟨plane.along (endHom t t.2).top (shift (t, 0))
    (endHom_top_apply t _) 1⟩⟩

/-- The interval with the untwisted bundle as a side of squares, which meets the bottom and the top
at right angles. -/
abbrev pointSide (G : Type) [Group G] : (bundlePoint G).Side where
  halo := (bundlePoint G).halo
  fStructure := (bundlePoint G).fStructure
  turn := pointTurn
  turnRestriction := plane.along pointTurn _ pointTurn_apply 1
  cylinder := pointCylinder G

/-- An arc is a cylinder over the point. Two of them one after the other are the same cylinder
again, as for a topological structure, exactly when its bundle is identified with that of the point
in the same way at both ends. -/
theorem exists_cylinderOn_iff {a b : G} :
    (∃ c : (bundlePoint G).CylinderOn, c.bord = arc a b ∧
      ∃ g : c.bord.Gluing c.bord c.bord, g.IsStack c.cyl) ↔ a = b := by
  constructor
  · rintro ⟨c, hc, g, -⟩
    rw [hc] at g
    have h₁ : a = clutch g.fstRestriction i₀ * a :=
      clutch_eq_mul g.restrictsIn_comm (0 : EuclideanSpace ℝ (Fin 0))
    have h₂ : b = clutch g.sndRestriction i₁ * b :=
      clutch_eq_mul g.restrictsOut_comm (0 : EuclideanSpace ℝ (Fin 0))
    have h₃ : clutch g.fstRestriction i₁ * b = clutch g.sndRestriction i₀ * a :=
      clutch_mul_eq g.agreeOn (0 : EuclideanSpace ℝ (Fin 0))
    rw [← clutch_eq_of_joined g.fstRestriction rfl rfl joined_interval, mul_eq_right.1 h₁.symm,
      clutch_eq_of_joined g.sndRestriction rfl rfl joined_interval, mul_eq_right.1 h₂.symm, one_mul,
      one_mul] at h₃
    exact h₃.symm
  · rintro rfl
    exact ⟨{ pointCylinder G with
      bord := arc a a
      restricts_slice t := ⟨endHom t t.2, ⟨plane.along (endHom t t.2).top (shift (t, 0))
        (endHom_top_apply t _) 1⟩⟩ }, rfl,
      (glueArcs 1 1 rfl (one_mul _) (one_mul _) : (arc a a).Gluing (arc a a) (arc a a)),
      halfMap 0, halfMap 2⁻¹, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The identity before a map of `F`-structures does not change it. -/
theorem refl_factors {X Y : SmoothManifoldCat} {d : ℕ} {h : X.CoorientedHalation d}
    {h' : Y.CoorientedHalation d} {φ : X.M → Y.M} {σ : h.FStructure (bundles G d)}
    {τ : h'.FStructure (bundles G d)} {g : h.Germ h'.Y (h'.emb.toFun ∘ φ)}
    (r : σ.Restriction τ g) : (FStructure.Restriction.refl σ).Factors r r :=
  factors_of_value r.i (𝟙 _) (𝟙 _) rfl rfl rfl r.range_subset fun _ => mul_one _

/-- The corner of the square at the end `e` of the horizontal edge `w`, which is the end `w` of the
side `e`. -/
theorem agreeOnComp_corner {e w : ℝ} (he : e ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1)
    {a v p : G} (h : v * a = p) :
    FStructure.Restriction.AgreeOnComp (.refl (bundlePoint G).fStructure)
      (plane.along (hd₁ := intervalHalo.top.dim_eq) (co₁ := intervalHalo.top.coorientation)
        (endHom e he).top (shift (e, 0)) (endHom_top_apply e he) a)
      (plane.along (hd₁ := squareHalo.dim_eq) (co₁ := squareHalo.coorientation) (edgeGerm w hw)
        (shift (0, w)) (edgeGerm_apply w hw) v)
      (pointSide G).turnRestriction
      (plane.along (hd₁ := intervalHalo.top.dim_eq) (co₁ := intervalHalo.top.coorientation)
        (endHom w hw).top (shift (w, 0)) (endHom_top_apply w hw) 1)
      (plane.along (hd₁ := squareHalo.dim_eq) (co₁ := squareHalo.coorientation)
        (sideTurnGerm e he) _ (sideTurnGerm_apply e he) p) := by
  refine ⟨(endHom e he).top, sideEnd w hw, _, plane.along (sideEnd w hw) _ (sideEnd_apply w hw) 1,
    refl_factors _, plane.factors_along pointTurn (endHom w hw).top (sideEnd w hw)
      pointTurn_apply (endHom_top_apply w hw) (sideEnd_apply w hw) ⊤ (subset_univ _) (fun y _ => ?_)
      (one_mul 1),
    plane.agreeOn_along (endHom e he).top (sideEnd w hw) (edgeGerm w hw) (sideTurnGerm e he)
      (endHom_top_apply e he) (sideEnd_apply w hw) (edgeGerm_apply w hw) (sideTurnGerm_apply e he) ⊤
      (subset_univ _) (fun y _ => ?_) ?_⟩
  · change quarterTurn.symm y + 0 + (w, 0) = quarterTurn.symm y + (w, 0)
    rw [add_zero]
  · change y + (e, 0) + (0, w) = quarterTurn (quarterTurn.symm y + (w, 0)) + (e, 0)
    rw [map_add, ContinuousLinearEquiv.apply_symm_apply, quarterTurn_apply]
    ext <;> simp
  · rw [mul_one, h]

/-- The square with the trivial bundle, between two arcs whose bundles have the same parallel
transport. -/
def square {a b a' b' : G} (h : a⁻¹ * b = a'⁻¹ * b') :
    (arc a b).TwoBordism (arc a' b') (pointSide G) (pointSide G) where
  toTwoBordism := idSquareBord_prepWitness
  fStructure := plane.bundle G squareEmb _ _
  restrictsV := plane.along (edgeGerm 0 _) _ (edgeGerm_apply 0 _) 1
  restrictsW := plane.along (edgeGerm 1 _) _ (edgeGerm_apply 1 _) (a * a'⁻¹)
  cylGermA := sideTurnGerm 0 (left_mem_Icc.2 zero_le_one)
  restrictsA := plane.along (sideTurnGerm 0 _) _ (sideTurnGerm_apply 0 _) a
  cylGermB := sideTurnGerm 1 (right_mem_Icc.2 zero_le_one)
  restrictsB := plane.along (sideTurnGerm 1 _) _ (sideTurnGerm_apply 1 _) b
  agreeOn_zero_A := agreeOnComp_corner _ _ (one_mul a)
  agreeOn_one_A := agreeOnComp_corner _ _ (inv_mul_cancel_right a a')
  agreeOn_zero_B := agreeOnComp_corner _ _ (one_mul b)
  agreeOn_one_B := agreeOnComp_corner _ _ (by rw [mul_assoc, ← h, mul_inv_cancel_left])

/-- The product of three identifications that agree with three others. -/
theorem clutch_of_agreeOnComp {d : ℕ} {X₀ X₁ X₂ X₃ X₄ X₅ : SmoothManifoldCat}
    {h₀ : X₀.CoorientedHalation d} {h₁ : X₁.CoorientedHalation d} {h₂ : X₂.CoorientedHalation d}
    {h₃ : X₃.CoorientedHalation d} {h₄ : X₄.CoorientedHalation d} {h₅ : X₅.CoorientedHalation d}
    {φ₀ : X₀.M → X₄.M} {φ₁ : X₄.M → X₁.M} {θ₀ : X₀.M → X₅.M} {φ₂ : X₅.M → X₂.M} {ψ₁ : X₁.M → X₃.M}
    {ψ₂ : X₂.M → X₃.M} {ρ : h₀.FStructure (bundles G d)} {σ₀ : h₄.FStructure (bundles G d)}
    {τ₀ : h₅.FStructure (bundles G d)} {σ₁ : h₁.FStructure (bundles G d)}
    {σ₂ : h₂.FStructure (bundles G d)} {τ : h₃.FStructure (bundles G d)}
    {g₀ : h₀.Germ h₄.Y (h₄.emb.toFun ∘ φ₀)} {g₁ : h₄.Germ h₁.Y (h₁.emb.toFun ∘ φ₁)}
    {k₀ : h₀.Germ h₅.Y (h₅.emb.toFun ∘ θ₀)} {g₂ : h₅.Germ h₂.Y (h₂.emb.toFun ∘ φ₂)}
    {χ₁ : h₁.Germ h₃.Y (h₃.emb.toFun ∘ ψ₁)} {χ₂ : h₂.Germ h₃.Y (h₃.emb.toFun ∘ ψ₂)}
    {s₀ : ρ.Restriction σ₀ g₀} {s₁ : σ₀.Restriction σ₁ g₁} {r₁ : σ₁.Restriction τ χ₁}
    {t₀ : ρ.Restriction τ₀ k₀} {s₂ : τ₀.Restriction σ₂ g₂} {r₂ : σ₂.Restriction τ χ₂}
    (h : s₀.AgreeOnComp s₁ r₁ t₀ s₂ r₂) (x : X₀.M) :
    clutch r₁ (φ₁ (φ₀ x)) * (clutch s₁ (φ₀ x) * clutch s₀ x) =
      clutch r₂ (φ₂ (θ₀ x)) * (clutch s₂ (θ₀ x) * clutch t₀ x) := by
  obtain ⟨_, _, s, t, hs, ht, h⟩ := h
  rw [← clutch_eq_mul hs, ← clutch_eq_mul ht]
  exact clutch_mul_eq h x

/-- There is a 2-bordism with trivial bundle between two arcs exactly when their bundles have the
same parallel transport from end to end: the identifications on the four edges of a square agree at
the corners. -/
theorem exists_twoBordism_iff {a b a' b' : G} :
    (∃ S : (arc a b).TwoBordism (arc a' b') (pointSide G) (pointSide G),
      S.fStructure.s = trivial G _) ↔ a⁻¹ * b = a'⁻¹ * b' := by
  refine ⟨fun ⟨S, hS⟩ => ?_, fun h => ⟨square h, rfl⟩⟩
  have h₁ : clutch S.restrictsV i₀ * (a * 1) = clutch S.restrictsA i₀ * (1 * 1) :=
    clutch_of_agreeOnComp S.agreeOn_zero_A (0 : EuclideanSpace ℝ (Fin 0))
  have h₂ : clutch S.restrictsW i₀ * (a' * 1) = clutch S.restrictsA i₁ * (1 * 1) :=
    clutch_of_agreeOnComp S.agreeOn_one_A (0 : EuclideanSpace ℝ (Fin 0))
  have h₃ : clutch S.restrictsV i₁ * (b * 1) = clutch S.restrictsB i₀ * (1 * 1) :=
    clutch_of_agreeOnComp S.agreeOn_zero_B (0 : EuclideanSpace ℝ (Fin 0))
  have h₄ : clutch S.restrictsW i₁ * (b' * 1) = clutch S.restrictsB i₁ * (1 * 1) :=
    clutch_of_agreeOnComp S.agreeOn_one_B (0 : EuclideanSpace ℝ (Fin 0))
  rw [← clutch_eq_of_joined S.restrictsA rfl hS joined_interval] at h₂
  rw [← clutch_eq_of_joined S.restrictsB rfl hS joined_interval,
    ← clutch_eq_of_joined S.restrictsW rfl hS joined_interval] at h₄
  rw [← clutch_eq_of_joined S.restrictsV rfl hS joined_interval] at h₃
  simp only [mul_one] at h₁ h₂ h₃ h₄
  have h₅ : clutch S.restrictsV i₀ = clutch S.restrictsW i₀ * a' * a⁻¹ := by
    rw [h₂, ← h₁, mul_inv_cancel_right]
  rw [h₅, ← h₄, mul_assoc, mul_assoc, mul_left_cancel_iff] at h₃
  rw [← h₃, inv_mul_cancel_left]

/-- The halves of a side of the square lie in the halves of the square. -/
theorem agreeOn_side {e c : ℝ} (he : e ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 2⁻¹) {p q u v : G}
    (h : u * p = q * v) :
    FStructure.Restriction.AgreeOn
      (plane.along (hd₁ := squareHalo.dim_eq) (co₁ := squareHalo.coorientation)
        (sideTurnGerm e he) _ (sideTurnGerm_apply e he) p)
      (plane.along (hd₁ := squareHalo.dim_eq) (co₁ := squareHalo.coorientation) (upGerm c hc) _
        (upGerm_apply c hc) u)
      (plane.along (hd₁ := intervalHalo.top.dim_eq) (co₁ := intervalHalo.top.coorientation)
        (halfHom c hc).top (planeMap c) (halfHom_top_apply c hc) v)
      (plane.along (hd₁ := squareHalo.dim_eq) (co₁ := squareHalo.coorientation)
        (sideTurnGerm e he) _ (sideTurnGerm_apply e he) q) := by
  refine plane.agreeOn_along (sideTurnGerm e he) (halfHom c hc).top (upGerm c hc)
    (sideTurnGerm e he) (sideTurnGerm_apply e he) (halfHom_top_apply c hc) (upGerm_apply c hc)
    (sideTurnGerm_apply e he) ⊤ (subset_univ _) (fun y _ => ?_) h
  change (-y.2 + e, squeeze (y.1 + 0) + c) = (-y.2 + e, squeeze y.1 + c + 0)
  rw [add_zero, add_zero]

/-- Two squares stacked are the square, with the trivial bundles. -/
theorem isVerticalGluing_square {a b a' b' a'' b'' : G} (h : a⁻¹ * b = a'⁻¹ * b')
    (h' : a'⁻¹ * b' = a''⁻¹ * b'') :
    (square h).IsVerticalGluing (square h') (square (h.trans h')) := by
  refine ⟨Prod.map id (halfMap 0), Prod.map id (halfMap 2⁻¹), upGerm 0 zero_mem,
    upGerm 2⁻¹ half_mem,
    plane.along (upGerm 0 zero_mem) _ (upGerm_apply 0 _) 1,
    plane.along (upGerm 2⁻¹ half_mem) _ (upGerm_apply _ _) (a * a'⁻¹),
    glueArcs 1 1 rfl (one_mul _) (one_mul _), glueArcs 1 1 rfl (one_mul _) (one_mul _),
    HaloTwist.isSmoothClosedEmbedding_prodMap HaloTwist.isSmoothClosedEmbedding_id
      (isSmoothClosedEmbedding_halfMap zero_mem),
    HaloTwist.isSmoothClosedEmbedding_prodMap HaloTwist.isSmoothClosedEmbedding_id
      (isSmoothClosedEmbedding_halfMap half_mem), ?_, ?_,
    HaloTwist.preservesCoorientation_square _, HaloTwist.preservesCoorientation_square _, ?_,
    plane.agreeOn_along (edgeGerm 1 _) (edgeGerm 0 _) (upGerm 0 zero_mem) (upGerm 2⁻¹ half_mem)
      (edgeGerm_apply 1 _) (edgeGerm_apply 0 _) (upGerm_apply 0 _) (upGerm_apply _ _) flatStrip
      range_subset_flatStrip (fun y hy => ?_) ((one_mul _).trans (mul_one _).symm),
    plane.factors_along (edgeGerm 0 _) (upGerm 0 zero_mem) (edgeGerm 0 _) (edgeGerm_apply 0 _)
      (upGerm_apply 0 _) (edgeGerm_apply 0 _) flatStrip range_subset_flatStrip (fun y hy => ?_)
      (one_mul _),
    plane.factors_along (edgeGerm 1 _) (upGerm 2⁻¹ half_mem) (edgeGerm 1 _) (edgeGerm_apply 1 _)
      (upGerm_apply _ _) (edgeGerm_apply 1 _) flatStrip range_subset_flatStrip (fun y hy => ?_)
      (by rw [mul_assoc, inv_mul_cancel_left]),
    ⟨halfMap 0, halfMap 2⁻¹, fun _ _ => rfl, fun _ _ => rfl⟩,
    ⟨halfMap 0, halfMap 2⁻¹, fun _ _ => rfl, fun _ _ => rfl⟩,
    agreeOn_side _ zero_mem ((one_mul _).trans (mul_one _).symm),
    agreeOn_side _ half_mem ((inv_mul_cancel_right _ _).trans (mul_one _).symm),
    agreeOn_side _ zero_mem ((one_mul _).trans (mul_one _).symm),
    agreeOn_side _ half_mem (by rw [mul_assoc, ← h, mul_inv_cancel_left, mul_one])⟩
  · refine eq_univ_of_forall fun (q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) => ?_
    rcases range_halfMap_union.ge (mem_univ q.2) with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact Or.inl ⟨(q.1, t), Prod.ext rfl ht⟩
    · exact Or.inr ⟨(q.1, t), Prod.ext rfl ht⟩
  · ext (q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)
    constructor
    · rintro ⟨⟨(u : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1), rfl⟩,
        ⟨(v : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1), hv⟩⟩
      exact ⟨u.1, Prod.ext rfl (congrArg (halfMap 0)
        (halfMap_eq (congrArg Prod.snd hv).symm).symm)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨_, rfl⟩, (x, i₀), Prod.ext rfl halfMap_one.symm⟩
  · exact Filter.mem_of_superset Filter.univ_mem fun (y : ℝ × ℝ) _ =>
      Or.inl ⟨⟨(upMap 0).symm y, trivial⟩, (upMap 0).apply_symm_apply y⟩
  · have hy' := abs_lt.1 (show |y.2| < 8⁻¹ from hy)
    refine Prod.ext rfl ?_
    change squeeze (y.2 + 1) + 0 = squeeze (y.2 + 0) + 2⁻¹
    rw [squeeze_of_ge (by linarith), squeeze_of_le (by linarith)]
    norm_num
    ring
  · have hy' := abs_lt.1 (show |y.2| < 8⁻¹ from hy)
    refine Prod.ext rfl ?_
    change squeeze (y.2 + 0) + 0 = y.2 + 0
    rw [squeeze_of_le (by linarith), add_zero]
  · have hy' := abs_lt.1 (show |y.2| < 8⁻¹ from hy)
    refine Prod.ext rfl ?_
    change squeeze (y.2 + 1) + 2⁻¹ = y.2 + 1
    rw [squeeze_of_ge (by linarith), sub_add_cancel]

/-- Two squares side by side are the square, with the trivial bundles. -/
theorem isHorizontalGluing_square {a b c a' b' c' : G} (h : a⁻¹ * b = a'⁻¹ * b')
    (h' : b⁻¹ * c = b'⁻¹ * c') (h'' : a⁻¹ * c = a'⁻¹ * c') :
    (square h).IsHorizontalGluing (square h') (square h'')
      (glueArcs 1 1 rfl (one_mul _) (one_mul _)) (glueArcs 1 1 rfl (one_mul _) (one_mul _)) := by
  refine ⟨Prod.map (halfMap 0) id, Prod.map (halfMap 2⁻¹) id, asideGerm 0 zero_mem,
    asideGerm 2⁻¹ half_mem, plane.along (asideGerm 0 zero_mem) _ (asideGerm_apply 0 _) 1,
    plane.along (asideGerm 2⁻¹ half_mem) _ (asideGerm_apply _ _) 1,
    HaloTwist.isSmoothClosedEmbedding_prodMap (isSmoothClosedEmbedding_halfMap zero_mem)
      HaloTwist.isSmoothClosedEmbedding_id,
    HaloTwist.isSmoothClosedEmbedding_prodMap (isSmoothClosedEmbedding_halfMap half_mem)
      HaloTwist.isSmoothClosedEmbedding_id, ?_, ?_,
    HaloTwist.preservesCoorientation_square _, HaloTwist.preservesCoorientation_square _, ?_,
    plane.agreeOn_along (sideTurnGerm 1 _) (sideTurnGerm 0 _) (asideGerm 0 zero_mem)
      (asideGerm 2⁻¹ half_mem) (sideTurnGerm_apply 1 _) (sideTurnGerm_apply 0 _)
      (asideGerm_apply 0 _) (asideGerm_apply _ _) flatStrip range_subset_flatStrip
      (fun y hy => ?_) rfl,
    plane.factors_along (sideTurnGerm 0 _) (asideGerm 0 zero_mem) (sideTurnGerm 0 _)
      (sideTurnGerm_apply 0 _) (asideGerm_apply 0 _) (sideTurnGerm_apply 0 _) flatStrip
      range_subset_flatStrip (fun y hy => ?_) (one_mul _),
    plane.factors_along (sideTurnGerm 1 _) (asideGerm 2⁻¹ half_mem) (sideTurnGerm 1 _)
      (sideTurnGerm_apply 1 _) (asideGerm_apply _ _) (sideTurnGerm_apply 1 _) flatStrip
      range_subset_flatStrip (fun y hy => ?_) (one_mul _),
    plane.agreeOn_along (edgeGerm 0 _) (halfHom 0 zero_mem).top (asideGerm 0 zero_mem)
      (edgeGerm 0 _) (edgeGerm_apply 0 _) (halfHom_top_apply 0 _) (asideGerm_apply 0 _)
      (edgeGerm_apply 0 _) ⊤ (subset_univ _) (fun y _ => aside_edge 0 0 y) rfl,
    plane.agreeOn_along (edgeGerm 0 _) (halfHom 2⁻¹ half_mem).top (asideGerm 2⁻¹ half_mem)
      (edgeGerm 0 _) (edgeGerm_apply 0 _) (halfHom_top_apply _ _) (asideGerm_apply _ _)
      (edgeGerm_apply 0 _) ⊤ (subset_univ _) (fun y _ => aside_edge 2⁻¹ 0 y) rfl,
    plane.agreeOn_along (edgeGerm 1 _) (halfHom 0 zero_mem).top (asideGerm 0 zero_mem)
      (edgeGerm 1 _) (edgeGerm_apply 1 _) (halfHom_top_apply 0 _) (asideGerm_apply 0 _)
      (edgeGerm_apply 1 _) ⊤ (subset_univ _) (fun y _ => aside_edge 0 1 y)
      ((one_mul _).trans (mul_one _).symm),
    plane.agreeOn_along (edgeGerm 1 _) (halfHom 2⁻¹ half_mem).top (asideGerm 2⁻¹ half_mem)
      (edgeGerm 1 _) (edgeGerm_apply 1 _) (halfHom_top_apply _ _) (asideGerm_apply _ _)
      (edgeGerm_apply 1 _) ⊤ (subset_univ _) (fun y _ => aside_edge 2⁻¹ 1 y) ?_⟩
  · refine eq_univ_of_forall fun (q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) => ?_
    rcases range_halfMap_union.ge (mem_univ q.1) with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact Or.inl ⟨(t, q.2), Prod.ext ht rfl⟩
    · exact Or.inr ⟨(t, q.2), Prod.ext ht rfl⟩
  · ext (q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)
    constructor
    · rintro ⟨⟨(u : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1), rfl⟩,
        ⟨(v : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1), hv⟩⟩
      exact ⟨((0 : EuclideanSpace ℝ (Fin 0)), u.2), Prod.ext (congrArg (halfMap 0)
        (halfMap_eq (congrArg Prod.fst hv).symm).symm) rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨_, rfl⟩, (i₀, x.2), Prod.ext halfMap_one.symm rfl⟩
  · exact Filter.mem_of_superset Filter.univ_mem fun (y : ℝ × ℝ) _ =>
      Or.inl ⟨⟨(planeMap 0 : PlaneDiffeo).symm y, trivial⟩, (planeMap 0).apply_symm_apply y⟩
  · have hy' := abs_lt.1 (show |y.2| < 8⁻¹ from hy)
    refine Prod.ext ?_ rfl
    change squeeze (-y.2 + 1) + 0 = squeeze (-y.2 + 0) + 2⁻¹
    rw [squeeze_of_ge (by linarith), squeeze_of_le (by linarith)]
    norm_num
    ring
  · have hy' := abs_lt.1 (show |y.2| < 8⁻¹ from hy)
    refine Prod.ext ?_ rfl
    change squeeze (-y.2 + 0) + 0 = -y.2 + 0
    rw [squeeze_of_le (by linarith), add_zero]
  · have hy' := abs_lt.1 (show |y.2| < 8⁻¹ from hy)
    refine Prod.ext ?_ rfl
    change squeeze (-y.2 + 1) + 2⁻¹ = -y.2 + 1
    rw [squeeze_of_ge (by linarith), sub_add_cancel]
  · rw [one_mul, mul_one, mul_inv_eq_iff_eq_mul, mul_assoc, ← h, mul_inv_cancel_left]

/-- The square is a cylinder over the arc. -/
def arcCylinder (a b : G) : (arc a b).CylinderOn (pointSide G) (pointSide G) :=
  ⟨square rfl, Diffeomorph.refl _ _ _, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun t => ⟨edgeGerm t t.2, ⟨plane.along (edgeGerm t t.2) _ (edgeGerm_apply t t.2) 1⟩⟩⟩

/-- The cylinder over the arc stacked on itself gives itself. -/
instance (a b : G) : Fact ((arcCylinder a b).bord.IsVerticalGluing (arcCylinder a b).bord
    (arcCylinder a b).bord) :=
  have h (S : (arc a b).TwoBordism (arc a b) (pointSide G) (pointSide G))
      (hS : S = square rfl) : S.IsVerticalGluing S S := by
    subst hS
    exact isVerticalGluing_square rfl rfl
  ⟨h _ rfl⟩

/-- The square is the mapping cylinder of the isomorphism of its two arcs. -/
theorem isMappingCylinder_square {a b a' b' : G} (h : a⁻¹ * b = a'⁻¹ * b') :
    (square h).IsMappingCylinder (arcCylinder a b) (arcIso h) :=
  ⟨{toDiffeo := .refl _ _ _
    germ := .refl _
    preservesCoorientation := Germ.preservesCoorientation_refl _
    restriction := plane.along (Germ.refl _) (.refl _ _ _) (fun _ _ => rfl) 1
    restrictsV_comm := agreeOn_of_value (U := plane.M) (𝟙 _)
      (plane.move (shift (0, 0))) (𝟙 _) (𝟙 _) rfl rfl rfl rfl (fun x _ => ⟨x, rfl⟩)
      fun _ => rfl
    restrictsW_comm := plane.agreeOn_along _ _ _ _ (edgeGerm_apply 1 _) (fun _ _ => rfl)
      (fun _ _ => rfl) (edgeGerm_apply 1 _) ⊤ (subset_univ _) (fun _ _ => rfl)
      (by rw [mul_inv_cancel, mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one])
    restrictsA_comm := plane.factors_along _ _ _ (sideTurnGerm_apply 0 _) (fun _ _ => rfl)
      (sideTurnGerm_apply 0 _) ⊤ (subset_univ _) (fun _ _ => rfl) (one_mul a)
    restrictsB_comm := plane.factors_along _ _ _ (sideTurnGerm_apply 1 _) (fun _ _ => rfl)
      (sideTurnGerm_apply 1 _) ⊤ (subset_univ _) (fun _ _ => rfl) (one_mul b) }⟩

end AdditionalLemmas.StructuredBordism

end

end

section

open Set Topology Manifold CategoryTheory TopologicalSpace Opposite SmoothManifoldCat
open SmoothManifoldCat.CoorientedHalation HaloedBordism.EmptyBordism

universe v u

noncomputable section

namespace AdditionalLemmas.EmptyManifold

/-- At the corners of an empty 2-bordism nothing has to agree. -/
theorem agreeOnComp {d : ℕ}
    {F : Pseudofunctor (LocallyDiscrete (ManifoldWithInclusions.{0} d)ᵒᵖ) Cat.{v, u}} [OneOnEmpty F]
    {X₀ X₁ X₂ X₃ X₄ X₅ : SmoothManifoldCat} [IsEmpty X₀.M] [IsEmpty X₄.M] [IsEmpty X₅.M]
    {h₀ : X₀.CoorientedHalation d} {h₁ : X₁.CoorientedHalation d} {h₂ : X₂.CoorientedHalation d}
    {h₃ : X₃.CoorientedHalation d} {h₄ : X₄.CoorientedHalation d} {h₅ : X₅.CoorientedHalation d}
    {φ₀ : X₀.M → X₄.M} {φ₁ : X₄.M → X₁.M} {θ₀ : X₀.M → X₅.M} {φ₂ : X₅.M → X₂.M} {ψ₁ : X₁.M → X₃.M}
    {ψ₂ : X₂.M → X₃.M} {ρ : h₀.FStructure F} {σ₀ : h₄.FStructure F} {τ₀ : h₅.FStructure F}
    {σ₁ : h₁.FStructure F} {σ₂ : h₂.FStructure F} {τ : h₃.FStructure F}
    {g₀ : h₀.Germ h₄.Y (h₄.emb.toFun ∘ φ₀)} {g₁ : h₄.Germ h₁.Y (h₁.emb.toFun ∘ φ₁)}
    {k₀ : h₀.Germ h₅.Y (h₅.emb.toFun ∘ θ₀)} {g₂ : h₅.Germ h₂.Y (h₂.emb.toFun ∘ φ₂)}
    {χ₁ : h₁.Germ h₃.Y (h₃.emb.toFun ∘ ψ₁)} {χ₂ : h₂.Germ h₃.Y (h₃.emb.toFun ∘ ψ₂)}
    (s₀ : ρ.Restriction σ₀ g₀) (s₁ : σ₀.Restriction σ₁ g₁) (r₁ : σ₁.Restriction τ χ₁)
    (t₀ : ρ.Restriction τ₀ k₀) (s₂ : τ₀.Restriction σ₂ g₂) (r₂ : σ₂.Restriction τ χ₂) :
    s₀.AgreeOnComp s₁ r₁ t₀ s₂ r₂ :=
  ⟨emptyGerm _ _ _, emptyGerm _ _ _, restriction _, restriction _, factors _ _ _, factors _ _ _,
    agreeOn _ _ _ _⟩

/-- The identity is a smooth closed embedding. -/
theorem isSmoothClosedEmbedding_id (X : SmoothManifoldCat) :
    Bordism.IsSmoothClosedEmbedding X.I X.I (id : X.M → X.M) :=
  ⟨contMDiff_id, .id, fun x => by rw [mfderiv_id]; exact Function.injective_id⟩

/-- The identity of a halation covers a neighbourhood. -/
theorem range_refl_mem {X : SmoothManifoldCat} {k : ℕ} (h : X.CoorientedHalation k) :
    range (Germ.refl h).toEmb.toFun ∈ 𝓝ˢ (range h.emb.toFun) := by
  change range (Subtype.val : (Germ.refl h).nbhd.1 → h.Y.M) ∈ _
  rw [Subtype.range_coe]
  exact (Germ.refl h).nbhd.1.2.mem_nhdsSet.2 (Germ.refl h).nbhd.2.1

variable {n : ℕ}
  {F : Pseudofunctor (LocallyDiscrete (ManifoldWithInclusions.{0} (n + 2))ᵒᵖ) Cat.{v, u}}
  [OneOnEmpty F] {A B : FHaloedObject F} [IsEmpty A.X.M] [IsEmpty B.X.M]

/-- The empty 1-bordism. -/
def bordism (A B : FHaloedObject F) [IsEmpty A.X.M] [IsEmpty B.X.M] : FHaloedBordism A B where
  W := emptyCat (n + 1)
  finrank_eq := finrank_euclideanSpace_fin
  compactSpace := inferInstanceAs (CompactSpace Empty)
  halo := emptyHaloPair (emptyCat (n + 1)) n
  inclIn := isEmptyElim
  inclOut := isEmptyElim
  injective := ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  disjoint_range := Set.disjoint_left.2 fun _ ⟨x, _⟩ => isEmptyElim x
  range_union := by ext x; exact isEmptyElim x
  idIn := haloHom _ _ _
  idIn_normal x := isEmptyElim x
  idIn_top_normal x := isEmptyElim x
  idOut := haloHom _ _ _
  idOut_normal x := isEmptyElim x
  idOut_top_normal x := isEmptyElim x
  fStructure := fStructure _
  restrictsIn := restriction _
  restrictsOut := restriction _

instance : IsEmpty (bordism A B).W.M := inferInstanceAs (IsEmpty Empty)

/-- Gluing an empty 1-bordism to a 1-bordism `V` between empty manifolds gives `V`. -/
def gluing (V : FHaloedBordism A B) (V' : FHaloedBordism B B) [IsEmpty V'.W.M] :
    V.Gluing V' V where
  fst := id
  snd := isEmptyElim
  fstHom := .refl _
  sndHom := haloHom _ _ _
  isHaloGluing := ⟨isSmoothClosedEmbedding_id _, isSmoothClosedEmbedding_of_isEmpty _,
    by rw [range_id, univ_union], by
      rw [range_eq_empty (id ∘ V.inclOut)]
      exact eq_empty_of_forall_notMem fun _ ⟨_, x, _⟩ => isEmptyElim x,
    HaloPair.Hom.preservesCoorientation_refl _, ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩,
    commutes _ _ _ _, HaloPair.Hom.isComp_refl _, commutes _ _ _ _,
    Filter.mem_of_superset (range_refl_mem _) subset_union_left,
    Filter.mem_of_superset (range_refl_mem _) subset_union_left⟩
  fstRestriction := .refl _
  sndRestriction := restriction _
  agreeOn := agreeOn _ _ _ _
  restrictsIn_comm := factors _ _ _
  restrictsOut_comm := factors _ _ _

/-- The empty 1-bordism is the cylinder over an empty manifold. -/
def cylinder (A : FHaloedObject F) [IsEmpty A.X.M] : A.CylinderOn where
  bord := bordism A A
  cyl := ⟨⟨fun p => isEmptyElim p.1, isEmptyElim, fun p => isEmptyElim p.1, isEmptyElim⟩,
    fun p => isEmptyElim p.1, isEmptyElim⟩
  isCylinderAlong := ⟨isEmptyElim, isEmptyElim, verticalGerm _ _ _ _ _, emptyGerm _ _ _,
    exists_mem_nhdsSet_range _ _, exists_mem_nhdsSet_range _ _⟩
  restricts_slice _ := ⟨haloHom _ _ _, ⟨restriction _⟩⟩

instance : IsEmpty (cylinder A).bord.W.M := inferInstanceAs (IsEmpty Empty)

/-- The cylinder over an empty manifold stacked on itself gives itself. -/
theorem exists_isStack_cylinder (A : FHaloedObject F) [IsEmpty A.X.M] :
    ∃ g : (cylinder A).bord.Gluing (cylinder A).bord (cylinder A).bord,
      g.IsStack (cylinder A).cyl :=
  ⟨gluing _ _, id, id, fun a => isEmptyElim a, fun a => isEmptyElim a⟩

instance : IsEmpty (cylinder A : A.Side).cylinder.bord.W.M := inferInstanceAs (IsEmpty Empty)

/-- The empty 2-bordism. -/
def twoBordism (V W : FHaloedBordism A B) [IsEmpty V.W.M] [IsEmpty W.W.M] :
    V.TwoBordism W (cylinder A) (cylinder B) where
  S := emptyCat (n + 2)
  finrank_eq := finrank_euclideanSpace_fin
  compactSpace := inferInstanceAs (CompactSpace Empty)
  halo := emptyHalation (emptyCat (n + 2)) (n + 2)
  gV := isEmptyElim
  gW := isEmptyElim
  fA p := isEmptyElim p.1
  fB p := isEmptyElim p.1
  isEmbedding := ⟨isSmoothClosedEmbedding_of_isEmpty _, isSmoothClosedEmbedding_of_isEmpty _,
    @isSmoothClosedEmbedding_of_isEmpty ⟨_, _, _, A.X.M × unitInterval⟩ _
      ⟨fun p => isEmptyElim p.1⟩ _,
    @isSmoothClosedEmbedding_of_isEmpty ⟨_, _, _, B.X.M × unitInterval⟩ _
      ⟨fun p => isEmptyElim p.1⟩ _⟩
  disjoint := ⟨Set.disjoint_left.2 fun _ ⟨x, _⟩ => isEmptyElim x,
    Set.disjoint_left.2 fun _ ⟨p, _⟩ => isEmptyElim p.1⟩
  union_eq := by ext x; exact isEmptyElim x
  inter_eq := by ext x; exact isEmptyElim x
  corner := ⟨fun a => isEmptyElim a, fun b => isEmptyElim b⟩
  germV := emptyGerm _ _ _
  germV_normal x := isEmptyElim x
  germW := emptyGerm _ _ _
  germW_normal x := isEmptyElim x
  germA := verticalGerm _ _ _ _ _
  germB := verticalGerm _ _ _ _ _
  germ_corner_A := ⟨emptyGerm _ _ _, exists_mem_nhdsSet_range _ _, exists_mem_nhdsSet_range _ _⟩
  germ_corner_B := ⟨emptyGerm _ _ _, exists_mem_nhdsSet_range _ _, exists_mem_nhdsSet_range _ _⟩
  fStructure := fStructure _
  restrictsV := restriction _
  restrictsW := restriction _
  cylGermA := emptyGerm _ _ _
  restrictsA := restriction _
  cylGermB := emptyGerm _ _ _
  restrictsB := restriction _
  agreeOn_zero_A := agreeOnComp _ _ _ _ _ _
  agreeOn_one_A := agreeOnComp _ _ _ _ _ _
  agreeOn_zero_B := agreeOnComp _ _ _ _ _ _
  agreeOn_one_B := agreeOnComp _ _ _ _ _ _

instance {V W : FHaloedBordism A B} [IsEmpty V.W.M] [IsEmpty W.W.M] :
    IsEmpty (twoBordism V W).S.M := inferInstanceAs (IsEmpty Empty)

section OnlyEmpty

variable {n : ℕ} {A B : FHaloedObject (n := n) (onlyEmpty (n + 2))}

local instance (A : FHaloedObject (n := n) (onlyEmpty (n + 2))) : IsEmpty A.X.M :=
  isEmpty_of_onlyEmpty A.fStructure

local instance (V : FHaloedBordism A B) : IsEmpty V.W.M := isEmpty_of_onlyEmpty V.fStructure

local instance {V W : FHaloedBordism A B} {cA : A.CylinderOn} {cB : B.CylinderOn}
    (S : V.TwoBordism W cA cB) : IsEmpty S.S.M := isEmpty_of_onlyEmpty S.fStructure

/-- Any two 1-bordisms with a map to the empty space are isomorphic. -/
def bordismIso (V W : FHaloedBordism A B) : V.Iso W where
  toDiffeo := diffeo _ _
  hom := haloHom _ _ _
  preservesCoorientation := ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  idIn_comm := commutes _ _ _ _
  idOut_comm := commutes _ _ _ _
  restriction := restriction _
  restrictsIn_comm := factors _ _ _
  restrictsOut_comm := factors _ _ _

/-- Any two 2-bordisms with a map to the empty space are isomorphic. -/
def twoBordismIso {V W V' W' : FHaloedBordism A B} {cA : A.CylinderOn} {cB : B.CylinderOn}
    (S : V.TwoBordism W cA cB) (T : V'.TwoBordism W' cA cB) (p : V.Iso V') (q : W.Iso W') :
    S.Iso T p q where
  toDiffeo := diffeo _ _
  germ := emptyGerm _ _ _
  preservesCoorientation x := isEmptyElim x
  restriction := restriction _
  restrictsV_comm := agreeOn _ _ _ _
  restrictsW_comm := agreeOn _ _ _ _
  restrictsA_comm := factors _ _ _
  restrictsB_comm := factors _ _ _

/-- The empty 2-bordism is the cylinder over a 1-bordism with a map to the empty space. -/
def bordismCylinder (V : FHaloedBordism A B) : V.CylinderOn (cylinder A) (cylinder B) where
  bord := twoBordism V V
  cyl := ⟨⟨fun p => isEmptyElim p.1, isEmptyElim, fun p => isEmptyElim p.1, isEmptyElim⟩,
    fun p => isEmptyElim p.1, isEmptyElim⟩
  cyl_zero x := isEmptyElim x
  cyl_one x := isEmptyElim x
  cyl_inclIn a := isEmptyElim a
  cyl_inclOut b := isEmptyElim b
  restricts_slice _ := ⟨emptyGerm _ _ _, ⟨restriction _⟩⟩

/-- The empty 2-bordism stacked on itself gives itself. -/
theorem isVerticalGluing_bordismCylinder (V : FHaloedBordism A B) :
    (twoBordism V V : V.TwoBordism V (cylinder A) (cylinder B)).IsVerticalGluing
      (twoBordism V V) (twoBordism V V) :=
  ⟨isEmptyElim, isEmptyElim, emptyGerm _ _ _, emptyGerm _ _ _,
    restriction _, restriction _, gluing _ _, gluing _ _, isSmoothClosedEmbedding_of_isEmpty _,
    isSmoothClosedEmbedding_of_isEmpty _, by ext x; exact isEmptyElim x,
    by ext x; exact isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x,
    mem_nhdsSet_range _ _, agreeOn _ _ _ _, factors _ _ _, factors _ _ _,
    ⟨id, id, fun a => isEmptyElim a, fun a => isEmptyElim a⟩,
    ⟨id, id, fun a => isEmptyElim a, fun a => isEmptyElim a⟩,
    agreeOn _ _ _ _, agreeOn _ _ _ _, agreeOn _ _ _ _, agreeOn _ _ _ _⟩

/-- The cylinders over manifolds with a map to the empty space. -/
def cylinders (n : ℕ) : FHaloedObject.Cylinder (onlyEmpty (n + 2)) where
  obj A := cylinder A
  map _ :=
    { toDiffeo := diffeo _ _
      toDiffeo_cyl := fun a => isEmptyElim a
      hom := haloHom _ _ _
      preservesCoorientation := ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
      restriction := restriction _
      restrictsIn_comm := fun _ => agreeOn _ _ _ _
      restrictsOut_comm := fun _ => agreeOn _ _ _ _ }
  map_comp _ _ _ _ := ⟨commutes _ _ _ _, factors _ _ _⟩

/-- Only empty manifolds have a map to the empty space. -/
theorem isEmpty_of_mapToEmpty (n : ℕ) :
    ∀ A : FHaloedObject (n := n) (onlyEmpty (n + 2)), IsEmpty A.X.M :=
  fun _ => inferInstance

end OnlyEmpty

end AdditionalLemmas.EmptyManifold

end

end

section

open Set Topology Manifold CategoryTheory TopologicalSpace Opposite SmoothManifoldCat
open SmoothManifoldCat.CoorientedHalation HaloedBordism.EmptyBordism CodimOneHaloedSanity
open HaloedObject HaloedBordism AdditionalLemmas.HaloedAnnulus AdditionalLemmas.IntervalSqueeze
open AdditionalLemmas.EmptyManifold
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas.FlatBundle

/-- The empty manifold with its flat bundle. -/
def nothing (G : Type) [Group G] : FHaloedObject (n := 0) (bundles G 2) where
  toHaloedObject := emptyObj
  fStructure := fStructure _

instance (G : Type) [Group G] : IsEmpty (nothing G).X.M := inferInstanceAs (IsEmpty Empty)

/-- The circle with the trivial flat bundle. -/
def bundleCircle (G : Type) [Group G] : FHaloedBordism (nothing G) (nothing G) where
  toHaloedBordism := circle
  fStructure := ringSurface.bundle G zeroSectionEmb _ _
  restrictsIn := restriction _
  restrictsOut := restriction _

/-- The annulus with the trivial flat bundle, which is identified with that of the circle by `1` at
the bottom and by `g` at the top. -/
def bundleAnnulus {G : Type} [Group G] (g : G) :
    (bundleCircle G).TwoBordism (bundleCircle G) (cylinder (nothing G)) (cylinder (nothing G)) where
  toTwoBordism := annulus
  fStructure := ringSurface.bundle G cylinderEmb _ _
  restrictsV := ringSurface.along (levelGerm IdSquare.i₀) _ (levelGerm_apply _) 1
  restrictsW := ringSurface.along (levelGerm IdSquare.i₁) _ (levelGerm_apply _) g
  cylGermA := emptyGerm _ _ _
  restrictsA := restriction _
  cylGermB := emptyGerm _ _ _
  restrictsB := restriction _
  agreeOn_zero_A := agreeOnComp _ _ _ _ _ _
  agreeOn_one_A := agreeOnComp _ _ _ _ _ _
  agreeOn_zero_B := agreeOnComp _ _ _ _ _ _
  agreeOn_one_B := agreeOnComp _ _ _ _ _ _

instance {G : Type} [Group G] (g : G) : PathConnectedSpace (bundleAnnulus g).S.M :=
  have := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, left_mem_Icc.2 zero_le_one⟩)
  inferInstanceAs (PathConnectedSpace (Circle × Icc (0 : ℝ) 1))

/-- The transport of the bundle of an annulus from its bottom to its top. -/
theorem transport_annulus {G : Type} [Group G] (g : G) (x y : Circle) :
    transport (bundleAnnulus g) x y = g :=
  (congrArg (· * g) inv_one).trans (one_mul g)

/-- Gluing the empty 2-bordism to an annulus does not change it: the identification of the bundles
at the top may not be altered. -/
theorem isHorizontalGluing_annulus_iff {G : Type} [Group G] {g h : G} :
    (bundleAnnulus g).IsHorizontalGluing (twoBordism (bordism _ _) (bordism _ _))
      (bundleAnnulus h) (gluing _ _) (gluing _ _) ↔ g = h := by
  constructor
  · rintro ⟨j₁, j₂, χ₁, χ₂, r₁, r₂, -, -, -, -, -, -, -, -, -, -, hV, -, hW, -⟩
    have h₁ : clutch r₁ ((1, IdSquare.i₀) : Circle × Icc (0 : ℝ) 1) * 1 = 1 * 1 :=
      clutch_mul_eq hV (1 : Circle)
    have h₂ : clutch r₁ ((1, IdSquare.i₁) : Circle × Icc (0 : ℝ) 1) * g = h * 1 :=
      clutch_mul_eq hW (1 : Circle)
    have h₃ := clutch_eq_of_joined r₁ rfl rfl (joined_annulus 1)
    rw [← h₃, mul_right_cancel h₁, one_mul, mul_one] at h₂
    exact h₂
  · rintro rfl
    refine ⟨id, isEmptyElim, Germ.refl _, emptyGerm _ _ _, .refl _, restriction _,
      isSmoothClosedEmbedding_id _, isSmoothClosedEmbedding_of_isEmpty _,
      by rw [range_id, univ_union], ?_, Germ.preservesCoorientation_refl _, fun x => isEmptyElim x,
      Filter.mem_of_superset (range_refl_mem _) subset_union_left, EmptyManifold.agreeOn _ _ _ _,
      factors _ _ _, factors _ _ _, FStructure.Restriction.agreeOn_refl _,
      EmptyManifold.agreeOn _ _ _ _, FStructure.Restriction.agreeOn_refl _,
      EmptyManifold.agreeOn _ _ _ _⟩
    rw [range_eq_empty isEmptyElim, inter_empty]
    exact (range_eq_empty _).symm

/-- The neighbourhood `|t| < 1 / 8` of the circle in `S¹ × ℝ`. -/
def belt : Opens (Circle × ℝ) :=
  ⟨{y | |y.2| < 8⁻¹}, isOpen_lt ((continuous_abs (G := ℝ)).comp continuous_snd) continuous_const⟩

/-- The circle lies in the belt. -/
theorem range_subset_belt : range zeroSectionEmb.toFun ⊆ belt := by
  rintro _ ⟨x, rfl⟩
  change |(0 : ℝ)| < 8⁻¹
  norm_num

/-- Two annuli stacked are an annulus, whose twist is the product of theirs: a vertical gluing keeps
the identifications at the bottom and at the top. -/
theorem isVerticalGluing_annulus_iff {G : Type} [Group G] {g h k : G} :
    (bundleAnnulus g).IsVerticalGluing (bundleAnnulus h) (bundleAnnulus k) ↔ k = g * h := by
  constructor
  · intro H
    have e := transport_mul rfl rfl rfl H (1 : Circle) (1 : Circle) (1 : Circle)
    rwa [transport_annulus, transport_annulus, transport_annulus] at e
  rintro rfl
  refine ⟨Prod.map id (halfMap 0), Prod.map id (halfMap 2⁻¹), squeezeUpGerm 0 zero_mem,
    squeezeUpGerm 2⁻¹ half_mem,
    ringSurface.along (e₀ := cylinderEmb) (e₁ := cylinderEmb) (squeezeUpGerm 0 zero_mem) _
      (squeezeUpGerm_apply 0 _) 1,
    ringSurface.along (e₀ := cylinderEmb) (e₁ := cylinderEmb) (squeezeUpGerm 2⁻¹ half_mem) _
      (squeezeUpGerm_apply _ _) g, gluing _ _, gluing _ _,
    isSmoothClosedEmbedding_annulus (isSmoothClosedEmbedding_halfMap zero_mem),
    isSmoothClosedEmbedding_annulus (isSmoothClosedEmbedding_halfMap half_mem), ?_, ?_,
    preservesCoorientation_annulus _, preservesCoorientation_annulus _, ?_, ?_, ?_, ?_,
    ⟨id, id, fun a => isEmptyElim a, fun a => isEmptyElim a⟩,
    ⟨id, id, fun a => isEmptyElim a, fun a => isEmptyElim a⟩, EmptyManifold.agreeOn _ _ _ _,
    EmptyManifold.agreeOn _ _ _ _, EmptyManifold.agreeOn _ _ _ _, EmptyManifold.agreeOn _ _ _ _⟩
  · refine eq_univ_of_forall fun (q : Circle × Icc (0 : ℝ) 1) => ?_
    rcases isHaloGluing_interval.2.2.1.ge (mem_univ q.2) with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact Or.inl ⟨(q.1, t), Prod.ext rfl ht⟩
    · exact Or.inr ⟨(q.1, t), Prod.ext rfl ht⟩
  · ext (q : Circle × Icc (0 : ℝ) 1)
    constructor
    · rintro ⟨⟨(u : Circle × Icc (0 : ℝ) 1), rfl⟩, ⟨(v : Circle × Icc (0 : ℝ) 1), hv⟩⟩
      exact ⟨u.1, Prod.ext rfl (congrArg (halfMap 0)
        (HaloedSquare.halfMap_eq (congrArg Prod.snd hv).symm).symm)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨_, rfl⟩, (x, IdSquare.i₀), Prod.ext rfl HaloedSquare.halfMap_one.symm⟩
  · exact Filter.mem_of_superset Filter.univ_mem fun (y : Circle × ℝ) _ =>
      Or.inl ⟨⟨(squeezeUp 0).symm y, ⟨⟩⟩, (squeezeUp 0).apply_symm_apply y⟩
  · refine ringSurface.agreeOn_along (levelGerm IdSquare.i₁) (levelGerm IdSquare.i₀)
      (squeezeUpGerm 0 zero_mem) (squeezeUpGerm 2⁻¹ half_mem) (levelGerm_apply _)
      (levelGerm_apply _) (squeezeUpGerm_apply 0 _) (squeezeUpGerm_apply _ _) belt
      range_subset_belt (fun y hy => ?_) ((one_mul g).trans (mul_one g).symm)
    have hy' := abs_lt.1 (show |y.2| < 8⁻¹ from hy)
    refine Prod.ext rfl ?_
    change squeeze (y.2 + 1) + 0 = squeeze (y.2 + 0) + 2⁻¹
    rw [squeeze_of_ge (by linarith), squeeze_of_le (by linarith)]
    norm_num
    ring
  · refine ringSurface.factors_along (levelGerm IdSquare.i₀) (squeezeUpGerm 0 zero_mem)
      (levelGerm IdSquare.i₀) (levelGerm_apply _) (squeezeUpGerm_apply 0 _) (levelGerm_apply _)
      belt range_subset_belt (fun y hy => ?_) (one_mul 1)
    have hy' := abs_lt.1 (show |y.2| < 8⁻¹ from hy)
    refine Prod.ext rfl ?_
    change squeeze (y.2 + 0) + 0 = y.2 + 0
    rw [squeeze_of_le (by linarith), add_zero]
  · refine ringSurface.factors_along (levelGerm IdSquare.i₁) (squeezeUpGerm 2⁻¹ half_mem)
      (levelGerm IdSquare.i₁) (levelGerm_apply _) (squeezeUpGerm_apply _ _) (levelGerm_apply _)
      belt range_subset_belt (fun y hy => ?_) rfl
    have hy' := abs_lt.1 (show |y.2| < 8⁻¹ from hy)
    refine Prod.ext rfl ?_
    change squeeze (y.2 + 1) + 2⁻¹ = y.2 + 1
    rw [squeeze_of_ge (by linarith), sub_add_cancel]

/-- The annulus with the untwisted bundle is a cylinder over the circle. -/
def circleCylinder (G : Type) [Group G] :
    (bundleCircle G).CylinderOn (cylinder (nothing G)) (cylinder (nothing G)) where
  bord := bundleAnnulus 1
  cyl := Diffeomorph.refl _ _ _
  cyl_zero _ := rfl
  cyl_one _ := rfl
  cyl_inclIn a := isEmptyElim a
  cyl_inclOut a := isEmptyElim a
  restricts_slice t := ⟨levelGerm t, ⟨ringSurface.along (levelGerm t) _ (levelGerm_apply t) 1⟩⟩

/-- The cylinder over the circle stacked on itself gives itself. -/
instance (G : Type) [Group G] : Fact ((circleCylinder G).bord.IsVerticalGluing
    (circleCylinder G).bord (circleCylinder G).bord) :=
  have h : (bundleAnnulus (1 : G)).IsVerticalGluing (bundleAnnulus 1) (bundleAnnulus 1) :=
    isVerticalGluing_annulus_iff.2 (one_mul 1).symm
  ⟨h⟩

/-- Two copies of an annulus stacked are the same cylinder over the circle again, as for a
topological structure, exactly when the bundle of the circle is put at its bottom and at its top in
the same way. -/
theorem exists_cylinderOn_annulus_iff {G : Type} [Group G] {g : G} :
    (∃ c : (bundleCircle G).CylinderOn (cylinder (nothing G)) (cylinder (nothing G)),
      c.bord = bundleAnnulus g ∧ c.bord.IsVerticalGluing c.bord c.bord) ↔ g = 1 := by
  constructor
  · rintro ⟨c, hc, h⟩
    rw [hc, isVerticalGluing_annulus_iff] at h
    exact left_eq_mul.1 h
  · rintro rfl
    exact ⟨circleCylinder G, rfl, Fact.out⟩

/-- The automorphism of the trivial bundle of the circle that is given by the element `h` of `G`. -/
def turnCircle {G : Type} [Group G] (h : G) : (bundleCircle G).Iso (bundleCircle G) where
  toDiffeo := .refl _ _ _
  hom := .refl _
  preservesCoorientation := HaloPair.Hom.preservesCoorientation_refl _
  idIn_comm := HaloPair.Hom.isComp_refl _
  idOut_comm := HaloPair.Hom.isComp_refl _
  restriction := ringSurface.along (Germ.refl _) (.refl _ _ _) (fun _ _ => rfl) h
  restrictsIn_comm := factors _ _ _
  restrictsOut_comm := factors _ _ _

/-- An annulus is the mapping cylinder of an automorphism of the bundle of the circle exactly when
its bundle is twisted by the inverse automorphism. -/
theorem isMappingCylinder_annulus_iff {G : Type} [Group G] {g h : G} :
    (bundleAnnulus g).IsMappingCylinder (circleCylinder G) (turnCircle h) ↔ g * h = 1 := by
  constructor
  · intro H
    have : PathConnectedSpace (circleCylinder G).bord.S.M :=
      inferInstanceAs (PathConnectedSpace (bundleAnnulus (1 : G)).S.M)
    have e : g = h⁻¹ := (transport_annulus g 1 1).symm.trans
      (transport_of_isMappingCylinder rfl rfl H (1 : Circle))
    rw [e, inv_mul_cancel]
  · intro hg
    exact ⟨{toDiffeo := .refl _ _ _
            germ := .refl _
            preservesCoorientation := Germ.preservesCoorientation_refl _
            restriction := ringSurface.along (Germ.refl _) (.refl _ _ _) (fun _ _ => rfl) 1
            restrictsV_comm := agreeOn_of_value (U := ringSurface.M) (𝟙 _)
              (ringSurface.move (raise 0)) (𝟙 _) (𝟙 _) rfl rfl rfl
              (ManifoldWithInclusions.Hom.ext (funext fun x =>
                congrArg unroll (unroll.symm_apply_apply (raise 0 (unroll.symm x)))))
              (fun x _ => ⟨x, rfl⟩) fun _ => rfl
            restrictsW_comm := ringSurface.agreeOn_along _ _ _ _ (levelGerm_apply _)
              (fun _ _ => rfl) (fun _ _ => rfl) (levelGerm_apply _) belt range_subset_belt
              (fun _ _ => rfl) ((mul_one 1).trans hg.symm)
            restrictsA_comm := factors _ _ _
            restrictsB_comm := factors _ _ _ }⟩

/-- Two annuli are isomorphic relative to the boundary exactly when their bundles have the same
parallel transport from bottom to top. -/
theorem isomorphic_annulus_iff {G : Type} [Group G] {g h : G} :
    (bundleAnnulus g).Isomorphic (bundleAnnulus h) ↔ g = h := by
  constructor
  · rintro ⟨φ⟩
    have h₁ : clutch φ.restriction ((1, IdSquare.i₀) : Circle × Icc (0 : ℝ) 1) * 1 = 1 * 1 :=
      clutch_mul_eq φ.restrictsV_comm (1 : Circle)
    have h₂ : clutch φ.restriction ((1, IdSquare.i₁) : Circle × Icc (0 : ℝ) 1) * g = h * 1 :=
      clutch_mul_eq φ.restrictsW_comm (1 : Circle)
    have h₃ := clutch_eq_of_joined φ.restriction rfl rfl (joined_annulus 1)
    rw [← h₃, mul_right_cancel h₁, one_mul, mul_one] at h₂
    exact h₂
  · rintro rfl
    exact ⟨{ toDiffeo := .refl _ _ _
             germ := .refl _
             preservesCoorientation := Germ.preservesCoorientation_refl _
             restriction := .refl _
             restrictsV_comm := FStructure.Restriction.agreeOn_refl _
             restrictsW_comm := FStructure.Restriction.agreeOn_refl _
             restrictsA_comm := factors _ _ _
             restrictsB_comm := factors _ _ _ }⟩

/-- Any two annuli are isomorphic over automorphisms of the bundles of their circles. -/
theorem nonempty_iso_annulus {G : Type} [Group G] (g h : G) :
    Nonempty ((bundleAnnulus g).Iso (bundleAnnulus h) (turnCircle 1) (turnCircle (h⁻¹ * g))) :=
  ⟨{ toDiffeo := .refl _ _ _
     germ := .refl _
     preservesCoorientation := Germ.preservesCoorientation_refl _
     restriction := ringSurface.along (Germ.refl _) (.refl _ _ _) (fun _ _ => rfl) 1
     restrictsV_comm := ringSurface.agreeOn_along _ _ _ _ (levelGerm_apply _) (fun _ _ => rfl)
       (fun _ _ => rfl) (levelGerm_apply _) belt range_subset_belt (fun _ _ => rfl) rfl
     restrictsW_comm := ringSurface.agreeOn_along _ _ _ _ (levelGerm_apply _) (fun _ _ => rfl)
       (fun _ _ => rfl) (levelGerm_apply _) belt range_subset_belt (fun _ _ => rfl)
       (by rw [one_mul, mul_inv_cancel_left])
     restrictsA_comm := factors _ _ _
     restrictsB_comm := factors _ _ _ }⟩

/-- The gluing of the empty 1-bordism to the circle that turns the bundle of the circle by `a`. -/
def turnGluing {G : Type} [Group G] (a : G) :
    (bundleCircle G).Gluing (bordism (nothing G) (nothing G)) (bundleCircle G) :=
  { gluing (bundleCircle G) (bordism _ _) with
    fstRestriction := (turnCircle a).restriction
    agreeOn := EmptyManifold.agreeOn _ _ _ _
    restrictsIn_comm := factors _ _ _ }

/-- Gluing the empty 2-bordism to an annulus gives every other annulus as well when the gluing of
the circles at the top may turn the bundle. So the unit law of a structure holds only up to
isomorphisms of the 1-bordisms. -/
theorem isHorizontalGluing_turnGluing {G : Type} [Group G] (g h : G) :
    (bundleAnnulus g).IsHorizontalGluing (twoBordism (bordism _ _) (bordism _ _))
      (bundleAnnulus h) (turnGluing 1) (turnGluing (h⁻¹ * g)) := by
  refine ⟨id, isEmptyElim, Germ.refl _, emptyGerm _ _ _,
    ringSurface.along (e₀ := cylinderEmb) (e₁ := cylinderEmb) (Germ.refl (bundleAnnulus g).halo)
      (.refl _ _ _) (fun _ _ => rfl) 1, restriction _, isSmoothClosedEmbedding_id _,
    isSmoothClosedEmbedding_of_isEmpty _, eq_univ_of_forall fun x => .inl ⟨x, rfl⟩, ?_,
    Germ.preservesCoorientation_refl _, fun x => isEmptyElim x,
    Filter.mem_of_superset (range_refl_mem _) subset_union_left, EmptyManifold.agreeOn _ _ _ _,
    factors _ _ _, factors _ _ _,
    ringSurface.agreeOn_along _ _ _ _ (levelGerm_apply _) (fun _ _ => rfl) (fun _ _ => rfl)
      (levelGerm_apply _) belt range_subset_belt (fun _ _ => rfl) rfl,
    EmptyManifold.agreeOn _ _ _ _,
    ringSurface.agreeOn_along _ _ _ _ (levelGerm_apply _) (fun _ _ => rfl) (fun _ _ => rfl)
      (levelGerm_apply _) belt range_subset_belt (fun _ _ => rfl)
      (by rw [one_mul, mul_inv_cancel_left]), EmptyManifold.agreeOn _ _ _ _⟩
  rw [range_eq_empty isEmptyElim, inter_empty]
  exact (range_eq_empty _).symm

end AdditionalLemmas.FlatBundle

end

end

section

open Set Topology Manifold CategoryTheory TopologicalSpace Opposite SmoothManifoldCat
open SmoothManifoldCat.CoorientedHalation
open scoped ContDiff

universe v u

noncomputable section

namespace AdditionalLemmas.StructuredInclusion

/-- If `t` is `s` followed by `r`, the two ways from the source of `s` to the target of `r`
agree. -/
theorem agreeOn_of_factors {d : ℕ}
    {F : Pseudofunctor (LocallyDiscrete (ManifoldWithInclusions.{0} d)ᵒᵖ) Cat.{v, u}}
    {X₀ X₁ X₂ : SmoothManifoldCat} {h₀ : X₀.CoorientedHalation d} {h₁ : X₁.CoorientedHalation d}
    {h₂ : X₂.CoorientedHalation d} {φ : X₀.M → X₁.M} {ψ : X₁.M → X₂.M} {θ : X₀.M → X₂.M}
    {ρ : h₀.FStructure F} {σ : h₁.FStructure F} {τ : h₂.FStructure F}
    {g : h₀.Germ h₁.Y (h₁.emb.toFun ∘ φ)} {g' : h₁.Germ h₂.Y (h₂.emb.toFun ∘ ψ)}
    {g'' : h₀.Germ h₂.Y (h₂.emb.toFun ∘ θ)} {s : ρ.Restriction σ g} {r : σ.Restriction τ g'}
    {t : ρ.Restriction τ g''} (h : s.Factors r t) :
    FStructure.Restriction.AgreeOn s r (.refl ρ) t := by
  obtain ⟨U, k₁, k₂, k₃, e, eρ, eτ, hU, h⟩ := h
  refine ⟨U, k₁, k₂, k₃ ≫ t.i, k₃, e, rfl, eρ, eτ, hU, h.trans (congrArg (_ ≪≫ ·) ?_)⟩
  have h' : Iso.refl _ ≪≫ Iso.refl _ ≪≫ t.pull k₃ = t.pull k₃ := by
    rw [Iso.refl_trans, Iso.refl_trans]
  exact h'.symm.trans (congrArg (· ≪≫ Iso.refl _ ≪≫ t.pull k₃)
    (FStructure.Restriction.pull_refl ρ (k₃ ≫ t.i))).symm

/-- A diffeomorphism is a smooth closed embedding, whatever the local models. -/
theorem isSmoothClosedEmbedding_diffeomorph {X Y : SmoothManifoldCat}
    (Φ : Diffeomorph X.I Y.I X.M Y.M ∞) : Bordism.IsSmoothClosedEmbedding X.I Y.I Φ :=
  ⟨Φ.contMDiff, Φ.toHomeomorph.isClosedEmbedding, fun x =>
    (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective⟩

variable {n : ℕ}
  {F : Pseudofunctor (LocallyDiscrete (ManifoldWithInclusions.{0} (n + 2))ᵒᵖ) Cat.{v, u}}

/-- The identity as an inclusion. -/
def reflInclusion (A : FHaloedObject F) : A.Inclusion A where
  toFun := id
  isSmoothEmbedding := .id
  hom := .refl _
  preservesCoorientation := HaloPair.Hom.preservesCoorientation_refl _
  restriction := .refl _

/-- An isomorphism of 1-bordisms is an inclusion, whatever the local models of the two. -/
def isoInclusion {A B : FHaloedObject F} {V V' : FHaloedBordism A B} (p : V.Iso V') :
    V.Inclusion V' (reflInclusion A) (reflInclusion B) where
  toFun := p.toDiffeo
  isSmoothClosedEmbedding := isSmoothClosedEmbedding_diffeomorph p.toDiffeo
  hom := p.hom
  preservesCoorientation := p.preservesCoorientation
  idIn_comm := p.idIn_comm
  idOut_comm := p.idOut_comm
  restriction := p.restriction
  restrictsIn_comm := agreeOn_of_factors p.restrictsIn_comm
  restrictsOut_comm := agreeOn_of_factors p.restrictsOut_comm

end AdditionalLemmas.StructuredInclusion

end

end
