/-
Properties of the pull back of vanishing cycles.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.IdentityPullback
import Canon.Lemmas.FurtherTheory.LagrangianFloer.PowerClass
import Canon.Lemmas.FurtherTheory.LagrangianFloer.PullbackTriangle
import Canon.Lemmas.FurtherTheory.LagrangianFloer.SmoothPullback
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedCycles
import Canon.Lemmas.FurtherTheory.LagrangianFloer.VanishingSign
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Properties of the pull back of vanishing cycles

* The pull back does not depend on the choice of the map of the injective resolutions
  (`Q_map_extension`).  It is functorial (`Q_map_id`, `Q_map_comp`) and a map of distinguished
  triangles (`exists_triangle_hom`), and the exchange of the sheets of the double cover changes its
  sign (`Q_map_swap`).
* Along open embeddings and along submersions it is a quasi-isomorphism
  (`quasiIso_of_isOpenEmbedding`, `quasiIso_of_isSubmersionAt`), but not along branched covers
  (`quasiIso_branchedMap_iff`).
* In degree zero it composes functions with the map (`homologyMap_sectionClass`); for a power of a
  coordinate these are functions on the roots of unity (`homologyMap_rootClass`).
-/

noncomputable section

namespace FurtherTheory.LagrangianFloer.VanishingPullbackTest

open CategoryTheory Limits TopologicalSpace Opposite Set TopCat.Sheaf.Microlocal
open scoped Manifold ContDiff

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

/-- A holomorphic function on a complex manifold, with a double cover of the manifold and a set of
zeros. -/
structure Potential where
  /-- The model space. -/
  E : Type
  /-- The manifold. -/
  U : Type
  /-- The double cover. -/
  Q : Type
  [normedAddCommGroup : NormedAddCommGroup E]
  [normedSpace : NormedSpace ℂ E]
  [topologicalSpace : TopologicalSpace U]
  [chartedSpace : ChartedSpace E U]
  [isManifold : IsManifold 𝓘(ℂ, E) ω U]
  [coverTopology : TopologicalSpace Q]
  /-- The function. -/
  f : C^ω⟮𝓘(ℂ, E), U; 𝓘(ℂ), ℂ⟯
  /-- The projection. -/
  p : Q → U
  hp : IsDoubleCovering p
  /-- The set of zeros. -/
  X : Set U
  hX : ∀ x ∈ X, f x = 0

namespace Potential

attribute [local instance] normedAddCommGroup normedSpace topologicalSpace chartedSpace isManifold
  coverTopology

/-- A map of functions with double covers. -/
structure Hom (D' D : Potential) where
  /-- The map of manifolds. -/
  G : C(D'.U, D.U)
  /-- The map of double covers. -/
  m : C(D'.Q, D.Q)
  hf : ∀ u, D'.f u = D.f (G u)
  hG : MapsTo G D'.X D.X
  hm : ∀ y, D.p (m y) = G (D'.p y)
  hi : ∀ y z, D'.p y = D'.p z → m y = m z → y = z

variable {D D' D'' : Potential}

/-- The identity. -/
def Hom.id (D : Potential) : Hom D D :=
  ⟨.id _, .id _, fun _ => rfl, mapsTo_id _, fun _ => rfl, fun _ _ _ h => h⟩

/-- The composite. -/
def Hom.comp (g : Hom D' D) (g' : Hom D'' D') : Hom D'' D where
  G := g.G.comp g'.G
  m := g.m.comp g'.m
  hf u := (g'.hf u).trans (g.hf _)
  hG := g.hG.comp g'.hG
  hm y := (g.hm _).trans (congrArg g.G (g'.hm y))
  hi y z h e := g'.hi y z h (g.hi _ _ ((g'.hm y).trans ((congrArg g'.G h).trans (g'.hm z).symm)) e)

/-- The same map of manifolds, followed by the exchange of the sheets. -/
def Hom.swap (g : Hom D' D) : Hom D' D where
  __ := g
  m := (D.hp.sheetSwap : C(D.Q, D.Q)).comp g.m
  hm y := (D.hp.apply_otherPoint _).trans (g.hm y)
  hi y z h e := g.hi y z h (D.hp.sheetSwap.injective e)

variable (k : Type) [CommRing k] (g : Hom D' D) (g' : Hom D'' D')

/-- The vanishing cycles. -/
abbrev cycles (D : Potential) : SheafComplex k (TopCat.of D.X) :=
  vanishingCycles k D.f D.hp D.hX

/-- The map of the sets of zeros. -/
abbrev Hom.zeros : TopCat.of D'.X ⟶ TopCat.of D.X :=
  restrictMap g.G g.hG

/-- The pull back of the vanishing cycles. -/
abbrev Hom.pull : inverseImage k g.zeros (cycles k D) ⟶ cycles k D' :=
  vanishingCyclesPullback k g.G g.m g.hf g.hG g.hm g.hi

/-- A map of the injective resolutions on the covers by logarithms which extends the pull back of
the local systems. -/
structure Hom.Extension where
  /-- The map. -/
  map : (resolution k _).obj ((inverseImageFunctor k (expProjection D.f)).obj
      (localSystem k D.hp)) ⟶
    (directImageFunctor k (expCoverMap (G := TopCat.ofHom g.G) (exp_coverLog g.hf))).obj
      ((resolution k _).obj ((inverseImageFunctor k (expProjection D'.f)).obj
        (localSystem k D'.hp)))
  comm : (toCoverDirectImage k D.f).app (localSystem k D.hp) ≫ coverHom (exp_coverLog g.hf) map =
    localSystemMap k D.hp D'.hp g.G g.m g.hm g.hi ≫ (directImageFunctor k (TopCat.ofHom g.G)).map
      ((toCoverDirectImage k D'.f).app (localSystem k D'.hp))

/-- The map of vanishing cycles given by such a map. -/
def Hom.Extension.pull {k : Type} [CommRing k] {g : Hom D' D} (e : g.Extension k) :
    inverseImage k g.zeros (cycles k D) ⟶ cycles k D' :=
  restrictCone (i := subsetIncl D.X) (i' := subsetIncl D'.X) (j := g.zeros) rfl _ _ e.comm

/-- **The pull back does not depend on the choice** of the map of the injective resolutions. -/
theorem Q_map_extension (e : g.Extension k) :
    DerivedCategory.Q.map e.pull = DerivedCategory.Q.map (g.pull k) :=
  (Q_map_vanishingCyclesMap_eq _ (exp_coverLog g.hf) _ e.comm).symm

/-- **Pull back along the identity is the identity.** -/
theorem Q_map_id : DerivedCategory.Q.map ((Hom.id D).pull k) =
    DerivedCategory.Q.map (inverseImageId (cycles k D)).hom :=
  Q_map_vanishingCyclesPullback_id

/-- **Pull back along a composite map is the composite of the pull backs.** -/
theorem Q_map_comp : DerivedCategory.Q.map ((inverseImageFunctor k g'.zeros).map (g.pull k)) ≫
      DerivedCategory.Q.map (g'.pull k) =
    DerivedCategory.Q.map ((inverseImageComp g'.zeros g.zeros).hom.app (cycles k D)) ≫
      DerivedCategory.Q.map ((g.comp g').pull k) :=
  Q_map_vanishingCyclesPullback_comp _ _ _ _

/-- **The exchange of the sheets changes the sign.** -/
theorem Q_map_swap :
    DerivedCategory.Q.map (g.swap.pull k) = -DerivedCategory.Q.map (g.pull k) :=
  (congrArg (fun c => DerivedCategory.Q.map (vanishingCyclesMap k _ (exp_coverLog g.hf) c))
    (localSystemMap_eq_neg D.hp D'.hp g.G g.hm g.hi _ _ fun _ => rfl)).trans
      (Q_map_vanishingCyclesMap_neg _ (exp_coverLog g.hf) _)

/-- The triangle of the comparison of the local system with the nearby cycles, whose third object is
the complex of vanishing cycles. -/
abbrev triangle (D : Potential) : Pretriangulated.Triangle (SheafComplex k (TopCat.of D.X)) :=
  CochainComplex.mappingCone.triangle
    ((toNearbyCycles k (U := TopCat.of D.U) D.f (subsetIncl D.X)).app (localSystem k D.hp))

/-- **The pull back is a map of distinguished triangles**, with the pull backs of the local systems
and of the nearby cycles. -/
theorem exists_triangle_hom :
    ∃ (e : g.Extension k)
      (t : (inverseImageFunctor k g.zeros).mapTriangle.obj (triangle k D) ⟶ triangle k D'),
      t.hom₁ = restrictHom k (i := subsetIncl D.X) (i' := subsetIncl D'.X) (j := g.zeros)
          (G := TopCat.ofHom g.G) rfl (localSystemMap k D.hp D'.hp g.G g.m g.hm g.hi) ∧
        t.hom₂ = restrictHom k (i := subsetIncl D.X) (i' := subsetIncl D'.X) (j := g.zeros)
            (G := TopCat.ofHom g.G) rfl (coverHom (exp_coverLog g.hf) e.map) ∧
          t.hom₃ = g.pull k := by
  obtain ⟨e, he, h⟩ := exists_triangle_vanishingCyclesMap (i := subsetIncl D.X)
    (i' := subsetIncl D'.X) (j := g.zeros) (G := TopCat.ofHom g.G) rfl (exp_coverLog g.hf)
      (localSystemMap k D.hp D'.hp g.G g.m g.hm g.hi)
  exact ⟨⟨e, he⟩, h⟩

/-- **Vanishing cycles are local**: pull back along an open embedding is a quasi-isomorphism. -/
theorem quasiIso_of_isOpenEmbedding (h : Topology.IsOpenEmbedding g.G) : QuasiIso (g.pull k) :=
  quasiIso_vanishingCyclesPullback _ _ _ _ _ _ h

/-- **Smooth base change**: pull back along a submersion is a quasi-isomorphism, if the coefficients
form a field. -/
theorem quasiIso_of_isSubmersionAt (k : Type) [Field k] [MetrizableSpace D.U] [MetrizableSpace D'.U]
    (hs : ∀ x ∈ D'.X, Manifold.IsSubmersionAt 𝓘(ℂ, D'.E) 𝓘(ℂ, D.E) ω g.G x) :
    QuasiIso (g.pull k) := by
  have h : QuasiIso (oddVanishingCyclesPullback k (j := g.zeros) (G := TopCat.ofHom g.G)
      (i := subsetIncl D.X) (i' := subsetIncl D'.X) rfl g.hf
        (coverHomOver (hp := D.hp) (hp' := D'.hp) g.hm) (coverHomOver_comm g.hm g.hi)) := by
    refine quasiIso_of_stalkComplexMap _ _ fun x => ?_
    obtain ⟨F, _, _, hF⟩ := hs x x.2
    obtain ⟨Φ, hx, hΦ⟩ := exists_product_chart_of_isSubmersionAt hF
    let V₀ : Opens D.U := ⟨(chartAt D.E (g.G x)).source, (chartAt D.E (g.G x)).open_source⟩
    exact quasiIso_stalk_pullback_of_product _ g.hf _ _ D.hp.1 D'.hp.1
      (surjective_of_isDoubleCovering D'.hp) (exchangesSheets_coverSwap D.hp)
      (exchangesSheets_coverSwap D'.hp) x Φ hΦ hx V₀ (mem_chart_source D.E (g.G x)) inferInstance
  have e := derivedMap_vanishingCyclesOddIso_comp (k := k) (hp := D.hp) (hp' := D'.hp) g.hm g.hi
    D.hX D'.hX g.hf g.hG
  have h' := e ▸ IsIso.comp_isIso' (derivedIso (TopCat.Sheaf.pullback (ModuleCat.{0} k) g.zeros)
    (vanishingCyclesOddIso D.hp D.f D.hX)).isIso_hom
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 h)
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1
    (@IsIso.of_isIso_comp_right _ _ _ _ _ _ (vanishingCyclesOddIso D'.hp D'.f D'.hX).hom _ h')

/-- **Pull back of vanishing cycles composes functions with the map.**  In degree zero the vanishing
cycles at a point are the functions on the logarithms near it (`exists_sectionClass_eq`), modulo the
functions on the double cover (`sectionClass_eq_zero_iff`). -/
theorem homologyMap_sectionClass (x : D'.X) (W : Opens (TopCat.of D.U)) (hx : g.G x ∈ W)
    (s : logFunctions k D.hp D.f W) :
    HomologicalComplex.homologyMap (germsMap (g.pull k) x) 0
        (sectionClass k D.hp D.f (subsetIncl D.X) W hx s) =
      sectionClass k D'.hp D'.f (subsetIncl D'.X) ((Opens.map (TopCat.ofHom g.G)).obj W) hx
        (logFunctionMap k D.hp D'.hp g.hm g.hi (exp_coverLog g.hf) W s) := by
  have h := LagrangianFloer.homologyMap_sectionClass (k := k) (hp := D.hp) (hp' := D'.hp) g.hm g.hi
    (exp_coverLog (G := TopCat.ofHom g.G) g.hf) (i := subsetIncl D.X) (i' := subsetIncl D'.X)
      (j := g.zeros) rfl (x := x) W hx hx s
  exact h

end Potential

variable (k : Type) [CommRing k]

/-- **Branched covers**: the vanishing cycles of `z ^ n` in degree zero are the functions on the
`n`-th roots of unity modulo the constants, and pull back along `(z, v) ↦ (b z ^ a, A v)`, where
`b ^ n = 1`, composes these functions with `ζ ↦ b ζ ^ a`. -/
theorem homologyMap_rootClass {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup V'] [NormedSpace ℂ V'] (a n : ℕ+) {b : ℂ} (hb : b ^ (n : ℕ) = 1)
    (A : C(V', V)) (x : firstZeros V') :
    Function.Surjective (rootClass k (a * n) x) ∧
      (∀ g, rootClass k (a * n) x g = 0 ↔ ∃ r, ∀ ζ : ℂ, ζ ^ (a * n : ℕ) = 1 → g ζ = r) ∧
        ∀ g, HomologicalComplex.homologyMap (germsMap
          (j := restrictMap _ (mapsTo_branchedMap a b A)) (vanishingCyclesPullback k
            (hp := isDoubleCovering_fst (ℂ × V)) (hp' := isDoubleCovering_fst (ℂ × V'))
            (hX := firstPower_eq_zero V n) (hX' := firstPower_eq_zero V' (a * n))
            (branchedMap a b A) ((branchedMap a b A).prodMap (.id Bool))
            (firstPower_branchedMap V n a hb A) (mapsTo_branchedMap a b A) (fun _ => rfl)
            fun _ _ h h' => Prod.ext h (Prod.ext_iff.1 h').2) x) 0
              (rootClass k n (restrictMap _ (mapsTo_branchedMap a b A) x) g) =
          rootClass k (a * n) x fun ζ => g (b * ζ ^ (a : ℕ)) := by
  refine ⟨surjective_rootClass k _ x, rootClass_eq_zero_iff k _ x, fun g => ?_⟩
  have h := LagrangianFloer.homologyMap_rootClass k n a (b := b) (c := 0) (d := b) (by simp) A
    (j := restrictMap _ (mapsTo_branchedMap a b A)) rfl (l := coverLog (U := TopCat.of (ℂ × V')) _)
      (exp_coverLog (G := TopCat.ofHom (branchedMap a b A)) (firstPower_branchedMap V n a hb A))
        (fun _ => (add_zero _).symm) x g
  exact h

/-- **Pull back along a branched cover is not a quasi-isomorphism.** -/
theorem quasiIso_branchedMap_iff [Nontrivial k] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (a n : ℕ+) {b : ℂ} (hb : b ^ (n : ℕ) = 1) :
    QuasiIso (vanishingCyclesPullback k (hp := isDoubleCovering_fst (ℂ × V))
      (hp' := isDoubleCovering_fst (ℂ × V)) (hX := firstPower_eq_zero V n)
      (hX' := firstPower_eq_zero V (a * n)) (branchedMap a b (.id V))
      ((branchedMap a b (.id V)).prodMap (.id Bool)) (firstPower_branchedMap V n a hb (.id V))
      (mapsTo_branchedMap a b (.id V)) (fun _ => rfl)
      fun _ _ h h' => Prod.ext h (Prod.ext_iff.1 h').2) ↔ a = 1 := by
  refine ⟨fun h => by_contra fun ha => ?_, ?_⟩
  · let x : firstZeros V := ⟨0, rfl⟩
    have q := quasiIso_germsMap (j := restrictMap _ (mapsTo_branchedMap a b (.id V))) h x
    obtain ⟨c, hc⟩ := ((ConcreteCategory.isIso_iff_bijective _).1
      ((quasiIsoAt_iff_isIso_homologyMap _ 0).1 (q.1 0))).2
        (rootClass k (a * n) x fun ζ => if ζ = 1 then 1 else 0)
    obtain ⟨g, rfl⟩ := surjective_rootClass k n _ c
    obtain ⟨-, h₀, h₁⟩ := homologyMap_rootClass k a n hb (.id V) x
    obtain ⟨r, hr⟩ := (h₀ _).1 (((rootClass k (a * n) x).map_sub _ _).trans
      (sub_eq_zero.2 ((h₁ g).symm.trans hc)))
    have hζ := Complex.isPrimitiveRoot_exp a a.ne_zero
    have h₂ := hr 1 (one_pow _)
    have h₃ := hr _ ((pow_mul _ _ _).trans ((congrArg (· ^ (n : ℕ)) hζ.pow_eq_one).trans
      (one_pow _)))
    have ha' : (Complex.exp (2 * Real.pi * Complex.I / a) : ℂ) ≠ 1 := hζ.ne_one
      (lt_of_le_of_ne a.pos fun h => ha (PNat.coe_injective h.symm))
    simp only [Pi.sub_apply, one_pow, hζ.pow_eq_one, if_neg ha'] at h₂ h₃
    exact one_ne_zero (sub_right_injective (h₂.trans h₃.symm))
  · rintro rfl
    have hb₀ : b ≠ 0 := fun h => by simp [h] at hb
    refine quasiIso_vanishingCyclesPullback _ _ _ _ _ _ ?_
    convert ((Homeomorph.mulLeft₀ b hb₀).prodCongr (.refl V)).isOpenEmbedding using 1
    exact funext fun z => Prod.ext (congrArg (b * ·) (pow_one z.1)) rfl

end FurtherTheory.LagrangianFloer.VanishingPullbackTest

end
