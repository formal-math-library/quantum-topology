/-
Tests for the lasagna algebras of foam homology.
-/
import Canon.FoamCategories.Lasagna.LasagnaAlgebra
import Canon.FoamCategories.Lasagna.LinkHomology.Sanity
import Canon.FoamCategories.Lasagna.MovieMap.Sanity
import Canon.Lemmas.FurtherTheory.TreeChart.VerticalUnion
import Canon.Lemmas.FoamCategories.Lasagna.FlatShell
import Canon.Lemmas.FoamCategories.Lasagna.MovedCircle
import Canon.Lemmas.FoamCategories.Lasagna.RadialShells
import Canon.Lemmas.FoamCategories.Lasagna.TurnedCircle
import Canon.Lemmas.Lasagna.Cutting.Diagram
import Canon.Lemmas.Lasagna.DiagramReindex
import Canon.Lemmas.Lasagna.TwoHandle.KhR.Foam
import Canon.Lemmas.FurtherNotions.FoamAlgebra.StraightSplit
import Canon.Lemmas.FurtherProofs.SplitProduct.HomologyProduct
import Canon.Models.LasagnaBall.Radial
import Canon.Models.FurtherNotions.FoamAlgebra.NoColours
import Canon.Models.FurtherNotions.FoamAlgebra.TwoCircles

/-!
# Tests for `FoamCat.IsFoamKhRAlgebra`

* Two algebras of foam homology have the same modules on framed copies of drawn links, with the same
  maps of shells, of isotopies and of straight two-ball diagrams.
* For `N = 0` no link but the empty one has homology, and the lasagna algebra of the empty link is
  one of foam homology.
* Every drawn link has a vertically framed copy in the sphere.  There the rank in an algebra of foam
  homology is that of the diagram in the framed degree: on the unknot framed `1` it has a line in
  each of the bidegrees `(0, 2 i + 2 - 2 N)` with `i < N`, and nothing else.
* An algebra of foam homology has one rational line on the empty link, in the bidegree `(0, 0)`; so
  the algebra whose modules all vanish is not one.
* A radial diagram over the copy of a link is the product cobordism put in a shell, with its
  orientation; and in an algebra of foam homology every movie map of a product cobordism is the
  identity, as is that of the track of an isotopy of the sphere from the identity to itself.
* The birth of a circle, put in a shell, sends no class but zero to zero in an algebra of foam
  homology; the death after it, a sphere, is zero for `N ≥ 2` and the identity for `N = 1`.
* A circle on the left is the split union of itself and the empty link.  A circle is not split from
  itself, and the parts of a split union lie in the hemispheres of their balls.  The crossings of
  the left part come first, and so do the choices made there.
* Over a field the homology of a split union is the tensor product of that of its parts, by foams
  put side by side, and in an algebra of foam homology by a straight two-ball diagram; every split
  union has one.  For two circles side by side the ranks are `N`, `N` and `N²`.
* The empty link is the split union of two empty links; there the class of the empty foam is the
  unit for this product and for the values of straight two-ball diagrams.
* Over a field the diagram without balls and surface has the class of the empty foam as its value,
  and a diagram without balls the image of that class under the movies from the empty link that
  present its surface.
-/

noncomputable section

namespace FoamCat.LasagnaAlgebraSanity

open scoped Manifold ContDiff
open Metric GlFoam

open DrawnExamples

/-- Every drawn link has a vertically framed copy in the sphere. -/
theorem exists_isVerticalLink (X : DrawnLink) : ∃ K, Lasagna.IsVerticalLink K X.link :=
  FurtherTheory.TreeChart.exists_isVerticalLink X

/-- The rank in an algebra of foam homology is that of the diagram in the framed degree. -/
theorem finrank_space {k : Type} [Field k] {N : ℕ} {A : Lasagna.Theory.{0} k N}
    (hA : IsFoamKhRAlgebra A) (X : DrawnLink) {K : Lasagna.SphereLink}
    (hK : Lasagna.IsVerticalLink K X.link) (p : ℤ × ℤ) :
    Module.finrank k (A.space K p) =
      Module.finrank k (KhR.part N k X.diagram (framedDegree N X p)) := by
  obtain ⟨e, -⟩ := hA
  exact (e X K hK p).finrank_eq

/-- **Example.**  For `N = 0` no link but the empty one has homology, and the lasagna algebra of the
empty link is one of foam homology. -/
theorem exists_isFoamKhRAlgebra : ∀ (k : Type) [Field k],
    ∃ A : Lasagna.Theory.{0} k 0, IsFoamKhRAlgebra A :=
  fun k _ => ⟨_, FurtherNotions.FoamAlgebra.NoColours.isFoamKhRAlgebra_emptyTheory k⟩

/-- **The unknot framed `1`**: its diagram has a line of homology in the framed degree of each of
the bidegrees `(0, 2 i + 2 - 2 N)` with `i < N`, and nothing else; in an algebra of foam homology
these are the bidegrees of its modules.  So the framing lowers the quantum degree. -/
theorem exists_space_curl : ∃ K, Lasagna.IsVerticalLink K curl.link ∧
    ∀ N : ℕ, 2 ≤ N → ∀ (k : Type) [Field k] (p : ℤ × ℤ),
      Module.finrank k (KhR.part N k curl.diagram (framedDegree N curl p)) =
        (if ∃ i < N, p = (0, 2 * (i : ℤ) + 2 - 2 * N) then 1 else 0) ∧
      ∀ A : Lasagna.Theory.{0} k N, IsFoamKhRAlgebra A →
        Module.finrank k (A.space K p) =
          if ∃ i < N, p = (0, 2 * (i : ℤ) + 2 - 2 * N) then 1 else 0 := by
  obtain ⟨K, hK⟩ := exists_isVerticalLink curl
  refine ⟨K, hK, fun N hN k _ p => ?_⟩
  have hs : ∀ c, curl.diagram.crossingSign c = 1 := fun c =>
    if_pos (by simp [curl, DrawnDiagram.IsPositive, det2])
  have h1 : (∑ c, curl.diagram.crossingSign c) = 1 := by
    rw [Finset.sum_congr rfl fun c _ => hs c]
    rfl
  have h : framedDegree N curl p = (p.1, p.2 + ((N : ℤ) - 1)) := by rw [framedDegree, h1, mul_one]
  have key : Module.finrank k (KhR.part N k curl.diagram (framedDegree N curl p)) =
      if ∃ i < N, p = (0, 2 * (i : ℤ) + 2 - 2 * N) then 1 else 0 := by
    split_ifs with hp
    · obtain ⟨i, hi, rfl⟩ := hp
      rw [h, show (2 * (i : ℤ) + 2 - 2 * N) + ((N : ℤ) - 1) = 2 * i + 1 - N by ring]
      exact finrank_part_curl hN k hi
    · have := subsingleton_part_curl hN k (p := framedDegree N curl p) fun h1 i hi h2 => by
        rw [h] at h1 h2
        exact hp ⟨i, hi, Prod.ext h1 (by simp only at h2 ⊢; omega)⟩
      exact Module.finrank_zero_of_subsingleton
  exact ⟨key, fun A hA => (finrank_space hA curl hK p).trans key⟩

/-- An algebra of foam homology has one rational line on the empty link, in the bidegree
`(0, 0)`. -/
theorem finrank_space_empty {N : ℕ} {A : Lasagna.Theory.{0} ℚ N} (hA : IsFoamKhRAlgebra A)
    (j : ℤ) :
    ∃ K, Lasagna.IsVerticalLink K empty.link ∧
      Module.finrank ℚ (A.space K (0, j)) = if j = 0 then 1 else 0 := by
  obtain ⟨K, hK⟩ := exists_isVerticalLink empty
  refine ⟨K, hK, ?_⟩
  have h0 : (∑ c, empty.diagram.crossingSign c) = 0 := Finset.sum_eq_zero fun c _ => c.elim0
  rw [finrank_space hA empty hK, framedDegree, h0]
  dsimp only
  rw [mul_zero, add_zero]
  exact LinkHomologyTest.empty_finrank N j

/-- An algebra whose modules all vanish is not one of foam homology. -/
theorem not_isFoamKhRAlgebra_of_subsingleton :
    ∀ A : Lasagna.Theory.{0} ℚ 2, (∀ K p, Subsingleton (A.space K p)) →
      ¬ IsFoamKhRAlgebra A := fun A hA h => by
  obtain ⟨K, -, e⟩ := finrank_space_empty h 0
  have := hA K (0, 0)
  rw [Module.finrank_zero_of_subsingleton] at e
  simp at e

section agreement

open Lasagna Knot FurtherProofs.SplitProduct

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- **Two algebras of foam homology have the same operations.**  Their modules on the framed copies
of drawn links are isomorphic, and these isomorphisms commute with the maps of oriented cobordisms
in shells and with the transport along isotopies of the sphere, wherever a movie presents them, and
with the products of straight two-ball diagrams. -/
theorem exists_equiv : ∀ (N : ℕ) (k : Type) [CommRing k] (A B : Lasagna.Theory.{0} k N),
    IsFoamKhRAlgebra A → IsFoamKhRAlgebra B →
    ∃ φ : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link → ∀ p : ℤ × ℤ,
        A.space K p ≃ₗ[k] B.space K p,
      (∀ (X Y : DrawnLink) (K K' : SphereLink) (hK : IsVerticalLink K X.link)
        (hK' : IsVerticalLink K' Y.link) (S : LinkCobordism X.link Y.link)
        (E : Lasagna.Diagram (fun _ : Unit => K) K'), IsOrientedShellOver E S →
        (∃ f, IsMovieMap N k X Y S f) → ∀ p x,
          φ Y K' hK' _ (A.evaluate E (fun _ => p) fun _ => x) =
            B.evaluate E (fun _ => p) fun _ => φ X K hK p x) ∧
      (∀ (X Y : DrawnLink) (K K' : SphereLink) (hK : IsVerticalLink K X.link)
        (hK' : IsVerticalLink K' Y.link)
        (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
        (hgK : K.IsMappedTo g K')
        (G : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
          (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => G q.1 q.2) →
        (∀ x, G 0 x = x) → (∀ x, G 1 x = g x) →
        (∃ (S : LinkCobordism X.link Y.link) (f : _), (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
          (x, t) ∈ S.carrier ↔ stereoInv x ∈ G t '' K.carrier) ∧ IsMovieMap N k X Y S f) →
        ∀ p x, φ Y K' hK' p (A.transport g hg K K' hgK p x) =
          B.transport g hg K K' hgK p (φ X K hK p x)) ∧
      ∀ (X Y Z : DrawnLink) (L : Bool → SphereLink) (T : SphereLink)
        (hX : IsVerticalLink (L false) X.link) (hY : IsVerticalLink (L true) Y.link)
        (hZ : IsVerticalLink T Z.link) (E : Lasagna.Diagram L T),
        IsSplitUnion X Y Z → IsStraightSplit E →
        ∀ (d : Bool → ℤ × ℤ) (v : ∀ b, A.space (L b) (d b)) (w : ∀ b, B.space (L b) (d b)),
          w false = φ X _ hX _ (v false) → w true = φ Y _ hY _ (v true) →
            φ Z T hZ _ (A.evaluate E d v) = B.evaluate E d w := by
  rintro N k _ A B ⟨e, ht, hs, hc⟩ ⟨e', ht', hs', hc'⟩
  refine ⟨fun X K hK p => (e X K hK p).trans (e' X K hK p).symm, ?_, ?_, ?_⟩
  · rintro X Y K K' hK hK' S E hE ⟨f, hf⟩ p x
    refine (LinearEquiv.symm_apply_eq _).2 (Subtype.ext ?_)
    refine (hc X Y K K' hK hK' S f E hE hf p x).trans
      ((hc' X Y K K' hK hK' S f E hE hf p _).trans ?_).symm
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  · rintro X Y K K' hK hK' g hg hgK G hG h0 h1 ⟨S, f, hS, hf⟩ p x
    refine (LinearEquiv.symm_apply_eq _).2 (Subtype.ext ?_)
    refine (ht X Y K K' hK hK' g hg hgK G hG h0 h1 S f hS hf p x).trans
      ((ht' X Y K K' hK hK' g hg hgK G hG h0 h1 S f hS hf p _).trans ?_).symm
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  · intro X Y Z L T hX hY hZ E hU hE d v w hwX hwY
    refine (LinearEquiv.symm_apply_eq _).2 (Subtype.ext ?_)
    have hz := isSplitProduct_splitMul N k hU.2.2.2.1 X.uncoloured Y.uncoloured Z.uncoloured
      (e X _ hX _ (v false)).2 (e Y _ hY _ (v true)).2
    refine (hs X Y Z L T hX hY hZ E hU hE d v _ hz).trans
      (hs' X Y Z L T hX hY hZ E hU hE d w _ ?_).symm
    rw [hwX, hwY]
    simpa only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using hz

end agreement

section shell

open Lasagna Knot

open FoamCat.RadialShells

/-- The product of a link with `[r, 1]`, oriented by (radius, direction of the link), orients the
product cobordism put in the shell. -/
theorem orientsShell_coneFrames {n : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {K : SphereLink}
    (hK : K.tangents = {v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v =
      ⟨L.toSphere i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.toSphere i) t (1 : ℝ)⟩}) {r : ℝ} (hr : 0 < r) :
    OrientsShell (K.coneFrames r) (LinkCobordism.cylinder L) := by
  rintro ⟨x, τ⟩ ⟨-, h0, -⟩ ⟨u, su⟩ ⟨v, sv⟩ hc
  have hτ : (0 : ℝ) ≤ τ := h0
  obtain ⟨z, hz, ρ, hρ, α, β, γ, δ, hpos, hzw⟩ := hc
  rw [hK] at hz
  obtain ⟨i, t, a, ha, rfl⟩ := hz
  rw [Prod.ext_iff] at hzw
  obtain ⟨e1, e2⟩ := hzw
  have hp : ((1 + τ) / 2) • (stereoInv x : EuclideanSpace ℝ (Fin 4)) =
      ρ • (stereoInv (L i t) : EuclideanSpace ℝ (Fin 4)) := congrArg (fun z => z.proj) e1
  obtain rfl : ρ = (1 + τ) / 2 := by
    have := congrArg norm hp
    rwa [norm_smul, norm_smul, mem_sphere_zero_iff_norm.1 (stereoInv x).2,
      mem_sphere_zero_iff_norm.1 (stereoInv (L i t)).2, mul_one, mul_one,
      Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith [hρ.1]),
      eq_comm] at this
  obtain rfl : x = L i t :=
    stereoInv_injective (Subtype.ext (smul_right_injective _ (by linarith) hp))
  have f1 : fderiv ℝ Lasagna.radialPoint (L i t, τ) (u, su) = _ := congrArg (fun z => z.2) e1
  have f2 : fderiv ℝ Lasagna.radialPoint (L i t, τ) (v, sv) = _ := congrArg (fun z => z.2) e2
  simp only [sphereVec_toSphere, smul_smul] at f1 f2
  obtain ⟨rfl, hu⟩ := eq_of_fderiv_radialPoint f1
  obtain ⟨rfl, hv⟩ := eq_of_fderiv_radialPoint f2
  have hw : (0 : ℝ) < ‖deriv (L i) t‖ ^ 2 := by
    have := L.deriv_ne_zero i t
    positivity
  have hu' := congrArg (inner ℝ (deriv (L i) t)) hu
  have hv' := congrArg (inner ℝ (deriv (L i) t)) hv
  simp only [inner_smul_right, real_inner_self_eq_norm_sq] at hu' hv'
  show 0 < Knot.wedge (collarCoframe (L.velocityAt (L i t))) (v, 2 * γ) (u, 2 * α)
  simp only [L.velocityAt_apply, Knot.wedge, collarCoframe]
  simp
  have hc : 0 < (1 + τ) / 2 := by linarith
  refine lt_of_mul_lt_mul_left (a := (1 + τ) / 2) ?_ hc.le
  rw [← mul_assoc ((1 + τ) / 2), ← mul_assoc ((1 + τ) / 2), hu', hv']
  nlinarith [mul_pos (mul_pos hpos ha) hw]

/-- A radial diagram of inner radius `1/2` over the copy of a link in the sphere is the product
cobordism of the link put in a shell, with its orientation. -/
theorem isOrientedShellOver_of_isRadial {n : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {K : SphereLink}
    (hK : K.tangents = {v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v =
      ⟨L.toSphere i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.toSphere i) t (1 : ℝ)⟩})
    (D : Lasagna.Diagram (fun _ : Unit => K) K) (h : D.IsRadial)
    (hb : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (D.ball ()).toFun p = (1 / 2 : ℝ) • p) :
    IsOrientedShellOver D (LinkCobordism.cylinder L) := by
  obtain ⟨r, hr, hball⟩ := h.exists_isStraight
  obtain ⟨r', -, -, hball', hcar, -⟩ := h
  have he : EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈
      closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := by simp
  have he0 : (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) ≠ 0 := by simp
  obtain rfl : r = 1 / 2 := smul_left_injective ℝ he0 ((hball _ he).symm.trans (hb _ he))
  obtain rfl : r' = 1 / 2 := smul_left_injective ℝ he0 ((hball' _ he).symm.trans (hb _ he))
  have hmem : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      p ∈ K.carrier ↔ ∃ i t, L.toSphere i t = p := fun p => by
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [hK] at hv
      obtain ⟨i, t, a, -, rfl⟩ := hv
      exact ⟨i, t, rfl⟩
    · rintro ⟨i, t, rfl⟩
      refine ⟨⟨L.toSphere i t, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.toSphere i) t (1 : ℝ)⟩, ?_, rfl⟩
      rw [hK]
      exact ⟨i, t, 1, one_pos, rfl⟩
  refine ⟨⟨hb, ?_⟩, ?_⟩
  · rw [hcar]
    ext y
    constructor
    · rintro ⟨p, hp, ρ, hρ, rfl⟩
      obtain ⟨i, t, rfl⟩ := (hmem p).1 hp
      refine ⟨(L i t, 2 * ρ - 1), ⟨Set.mem_iUnion.2 ⟨i, t, rfl⟩, ?_, ?_⟩, ?_⟩
      · linarith [hρ.1]
      · linarith [hρ.2]
      · show ((1 + (2 * ρ - 1)) / 2) • _ = _
        congr 1
        ring
    · rintro ⟨⟨x, τ⟩, ⟨hx, h0, h1⟩, rfl⟩
      obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
      exact ⟨_, (hmem _).2 ⟨i, t, rfl⟩, (1 + τ) / 2,
        ⟨by linarith [show (0 : ℝ) ≤ τ from h0], by linarith [show τ ≤ (1 : ℝ) from h1]⟩, rfl⟩
  · intro q hq u v hw
    have hn : (1 / 2 : ℝ) ≤ ‖Lasagna.radialPoint q‖ := by
      have h1 : ‖(stereoInv q.1 : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
        mem_sphere_zero_iff_norm.1 (stereoInv q.1).2
      show (1 / 2 : ℝ) ≤ ‖((1 + q.2) / 2) • (stereoInv q.1 : EuclideanSpace ℝ (Fin 4))‖
      rw [norm_smul, h1, mul_one, Real.norm_of_nonneg (by linarith [hq.2.1])]
      linarith [hq.2.1]
    exact orientsShell_coneFrames L hK (by norm_num) q hq u v
      (hr.frames_inter ▸ (Set.mem_inter hw hn))

/-- Maps of the homology of a diagram that agree on the classes of a framed copy are equal. -/
theorem khR_hom_ext {k : Type} [CommRing k] {N : ℕ} {A : Lasagna.Theory.{0} k N} (X : DrawnLink)
    {K : SphereLink}
    (e : ∀ p : ℤ × ℤ, A.space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p))
    {f g : KhR N k X.diagram →ₗ[k] KhR N k X.diagram}
    (h : ∀ p (x : A.space K p), f (e p x).1 = g (e p x).1) : f = g := by
  refine LinearMap.ext fun z => ?_
  have hz : z ∈ ⨆ p, KhR.part N k X.diagram p := by
    rw [LinkHomologyTest.iSup_part]; trivial
  induction hz using Submodule.iSup_induction' with
  | mem p v hv =>
    obtain ⟨q, rfl⟩ : ∃ q, framedDegree N X q = p :=
      ⟨(p.1, p.2 - ((N : ℤ) - 1) * ∑ c, X.diagram.crossingSign c), by simp [framedDegree]⟩
    obtain ⟨x, hx⟩ := (e q).surjective ⟨v, hv⟩
    simpa only [hx] using h q x
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, map_add, hu, hv]

/-- In an algebra of foam homology every movie map of a product cobordism is the identity: the
clause on shells and the law of radial diagrams determine it. -/
theorem movieMap_cylinder_eq_id {k : Type} [CommRing k] {N : ℕ} {A : Lasagna.Theory.{0} k N}
    (hA : IsFoamKhRAlgebra A) (X : DrawnLink) {K : SphereLink} (hK : IsVerticalLink K X.link)
    (D : Lasagna.Diagram (fun _ : Unit => K) K) (hD : D.IsRadial)
    (hb : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (D.ball ()).toFun p = (1 / 2 : ℝ) • p)
    {f : KhR N k X.diagram →ₗ[k] KhR N k X.diagram}
    (hf : IsMovieMap N k X X (LinkCobordism.cylinder X.link) f) : f = LinearMap.id := by
  classical
  obtain ⟨e, -, -, he⟩ := hA
  have hS := isOrientedShellOver_of_isRadial X.link hK.1 D hD hb
  have key : ∀ (d q : ℤ × ℤ) (y : A.space K d) (x : A.space K q),
      DirectSum.of (fun p => A.space K p) d y = DirectSum.of (fun p => A.space K p) q x →
        (e X K hK d y).1 = (e X K hK q x).1 := fun d q y x h => by
    by_cases hdq : d = q
    · subst hdq
      rw [DirectSum.of_injective d h]
    · have hy : y = 0 := by
        simpa [DirectSum.of_eq_of_ne _ _ _ hdq] using congrArg (· d) h
      have hx : x = 0 := by
        simpa [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hdq)] using (congrArg (· q) h).symm
      subst hy hx
      simp
  exact khR_hom_ext X (e X K hK) fun q x =>
    (he X X K K hK hK _ f D hS hf q x).symm.trans (key _ _ _ _ (A.evaluate_radial' D hD q x))

/-- **Product cobordisms**: the product of each drawn link with an interval is the radial diagram of
its framed copy, put in a shell with its orientation, and where there is an algebra of foam homology
every movie of it has the identity as its map. -/
theorem exists_shell : ∀ X : DrawnLink,
    ∃ (K : SphereLink) (D : Lasagna.Diagram (fun _ : Unit => K) K),
      IsVerticalLink K X.link ∧ D.IsRadial ∧
      IsOrientedShellOver D (LinkCobordism.cylinder X.link) ∧
      ∀ (N : ℕ) (k : Type) [CommRing k] (A : Lasagna.Theory.{0} k N), IsFoamKhRAlgebra A →
        ∀ f, IsMovieMap N k X X (LinkCobordism.cylinder X.link) f → f = LinearMap.id := by
  intro X
  obtain ⟨K, hK⟩ := exists_isVerticalLink X
  obtain ⟨D, hD, hb⟩ := Lasagna.Diagram.exists_isRadial K (r := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨K, D, hK, hD, isOrientedShellOver_of_isRadial X.link hK.1 D hD hb,
    fun _ _ _ A hA f hf => movieMap_cylinder_eq_id hA X hK D hD hb hf⟩

/-- **Loops of diffeomorphisms act trivially**: in an algebra of foam homology a movie of the track
of an isotopy of the sphere from the identity to the identity has the identity as its map. -/
theorem movieMap_loop_eq_id {k : Type} [CommRing k] {N : ℕ} {A : Lasagna.Theory.{0} k N}
    (hA : IsFoamKhRAlgebra A) (X : DrawnLink) {K : SphereLink} (hK : IsVerticalLink K X.link)
    (G : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => G q.1 q.2))
    (h0 : ∀ x, G 0 x = x) (h1 : ∀ x, G 1 x = x) (S : LinkCobordism X.link X.link)
    (hS : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ S.carrier ↔ stereoInv x ∈ G t '' K.carrier)
    {f : KhR N k X.diagram →ₗ[k] KhR N k X.diagram} (hf : IsMovieMap N k X X S f) :
    f = LinearMap.id := by
  obtain ⟨e, he, -⟩ := hA
  refine khR_hom_ext X (e X K hK) fun q x => ?_
  exact (he X X K K hK hK (Diffeomorph.refl (𝓡 3) _ ∞) (Manifold.Orientation.Preserves.id _)
    (SphereLink.isMappedTo_refl K) G hG h0 h1 S f hS hf q x).symm.trans
      (congrArg (fun y => (e X K hK q y).1) (A.transport_refl' _ K _ q x))

/-- **Birth and death of a circle.**  The cap, up to isotopy, and the same disc backwards are
diagrams between the empty link and the framed circle, put in shells with their orientations.  In an
algebra of foam homology the birth sends no class but zero to zero, and the death after the birth,
a sphere, is zero for `N ≥ 2` and the identity for `N = 1`. -/
theorem exists_birth_death :
    ∃ (E : Lasagna.Diagram (fun _ : Unit => SphereLink.empty) roundUnknot)
      (D : Lasagna.Diagram (fun _ : Unit => roundUnknot) SphereLink.empty)
      (S : LinkCobordism RoundCircle.source.link RoundCircle.target.link),
      S.IsotopicB RoundCircle.cap ∧ IsOrientedShellOver E S ∧
      IsOrientedShellOver D RoundCircle.cap.reverse ∧
      ∀ (N : ℕ) (k : Type) [CommRing k] (A : Lasagna.Theory.{0} k N), IsFoamKhRAlgebra A →
        ∀ (p : ℤ × ℤ) (x : A.space SphereLink.empty p),
          (0 < N → A.evaluate E (fun _ => p) (fun _ => x) = 0 → x = 0) ∧
          (2 ≤ N → A.evaluate D (fun _ => E.surface.degree N fun _ => p)
            (fun _ => A.evaluate E (fun _ => p) fun _ => x) = 0) ∧
          (N = 1 → DirectSum.of (fun q => A.space SphereLink.empty q)
            (D.surface.degree N fun _ => E.surface.degree N fun _ => p)
            (A.evaluate D (fun _ => E.surface.degree N fun _ => p)
              fun _ => A.evaluate E (fun _ => p) fun _ => x) =
              DirectSum.of (fun q => A.space SphereLink.empty q) p x) := by
  have h0 : IsVerticalLink SphereLink.empty RoundCircle.source.link := isVerticalLink_empty _ rfl
  have hU := isVerticalLink_roundUnknot
  obtain ⟨E, S, hS, hE⟩ := RoundCircle.exists_isOrientedShellOver_cap h0 hU
  obtain ⟨D, hD⟩ := exists_isShellOver_of_flat RoundCircle.cap.reverse (fun _ h => h.1) hU h0
  have hD' := DeathShell.isOrientedShellOver hU hD
  refine ⟨E, D, S, hS, hE, hD', fun N k _ A hA p x => ?_⟩
  obtain ⟨e, -, -, he⟩ := hA
  have hbirth : ∀ f, IsMovieMap N k RoundCircle.source RoundCircle.target RoundCircle.cap f →
      (e RoundCircle.target _ hU _ (A.evaluate E (fun _ => p) fun _ => x)).1 =
        f (e RoundCircle.source _ h0 p x).1 := fun f hf =>
    he _ _ _ _ h0 hU S f E hE (MovieMapSanity.isMovieMap_of_isotopic hf S hS) p x
  have hcomp : ∀ f g, IsMovieMap N k RoundCircle.source RoundCircle.target RoundCircle.cap f →
      IsMovieMap N k RoundCircle.target RoundCircle.source RoundCircle.cap.reverse g →
      (e RoundCircle.source _ h0 _ (A.evaluate D (fun _ => E.surface.degree N fun _ => p)
        fun _ => A.evaluate E (fun _ => p) fun _ => x)).1 =
        (g.comp f) (e RoundCircle.source _ h0 p x).1 := fun f g hf hg =>
    (he _ _ _ _ hU h0 _ g D hD' hg _ _).trans (congrArg g (hbirth f hf))
  refine ⟨fun hN hx => ?_, fun hN => ?_, ?_⟩
  · obtain ⟨T, F, hF, hT, hinj⟩ := MovieMapSanity.exists_birthMap_injective hN
    have h := hbirth _ (.event (.inr (.inr (MovieMapSanity.isFlatEvent_birth T F hF hT)))
      (EmptyMovie.isotopicB_refl _))
    rw [hx, map_zero] at h
    exact (e _ _ h0 p).map_eq_zero_iff.1
      (Subtype.ext (hinj k (h.symm.trans (map_zero _).symm)))
  · obtain ⟨f, hf⟩ := MovieMapSanity.exists_movie_birth N k
    obtain ⟨F, hg, -⟩ := RoundCircle.exists_death_map (by omega : 0 < N) k
    have h := hcomp f _ hf hg
    rw [(MovieMapSanity.isMovieMap_sphere_iff N k _ hN).1
      (.comp hf hg (EmptyMovie.isotopicB_refl _))] at h
    exact (e _ _ h0 _).map_eq_zero_iff.1 (Subtype.ext h)
  · rintro rfl
    obtain ⟨f, hf⟩ := MovieMapSanity.exists_birth 1 k
    obtain ⟨T, F, hF, hT, -⟩ := exists_flatMap_death one_pos (show (2 : ℝ) ≤ 7 by norm_num)
    have hg := RoundCircle.isFlatEvent_death (k := k) T F hF hT
    have h := hcomp f _ (.event (.inr (.inr hf)) (EmptyMovie.isotopicB_refl _))
      (.event (.inr (.inr hg)) (EmptyMovie.isotopicB_refl _))
    rw [MovieMapSanity.death_comp_birth_one k _ _ hf hg] at h
    have key : ∀ (d q : ℤ × ℤ) (y : A.space SphereLink.empty d) (x : A.space SphereLink.empty q),
        d = q → (e RoundCircle.source _ h0 d y).1 = (e RoundCircle.source _ h0 q x).1 →
        DirectSum.of (fun p => A.space SphereLink.empty p) d y =
          DirectSum.of (fun p => A.space SphereLink.empty p) q x := by
      rintro d _ y x rfl h
      rw [(e RoundCircle.source _ h0 d).injective (Subtype.ext h)]
    exact key _ _ _ _ (by simp [Surface.degree, ← Prod.zero_eq_mk]) h

end shell

section monoidality

open scoped DirectSum TensorProduct
open FurtherProofs.SplitProduct FurtherNotions.FoamAlgebra

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- The empty link is the split union of two empty links. -/
theorem isSplitUnion_empty : IsSplitUnion empty empty empty := by
  have h : empty.link.carrier = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x hx => by
    obtain ⟨i, -⟩ := Set.mem_iUnion.1 hx
    exact i.elim0
  have : IsEmpty (Fin empty.diagram.numEdges) := Fin.isEmpty'
  refine ⟨fun x hx => ?_, fun x hx => ?_, by simp [h], ⟨isEmptyElim, isEmptyElim, rfl,
    Equiv.equivOfIsEmpty _ _, isEmptyElim, fun _ c => c.elim0⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  all_goals exact (h.subset hx).elim

/-- A circle on the left is the split union of itself and the empty link, in this order only. -/
theorem isSplitUnion_left :
    IsSplitUnion (MovedCircle.drawn (-5)) empty (MovedCircle.drawn (-5)) ∧
      ¬ IsSplitUnion empty (MovedCircle.drawn (-5)) (MovedCircle.drawn (-5)) := by
  have he : IsEmpty (Fin empty.diagram.numEdges) := Fin.isEmpty'
  have hneg : ∀ x ∈ (MovedCircle.drawn (-5)).link.carrier, x 0 < 0 := fun x hx => by
    linarith [(abs_le.1 (MovedCircle.abs_sub_le (-5) hx)).2]
  refine ⟨⟨hneg, fun x hx => ?_, (Set.union_eq_left.2 fun x hx => ?_).symm,
    ⟨fun (e : Fin 4) => ?_, isEmptyElim, rfl, Equiv.sumEmpty _ _, fun x => ?_, fun _ c => c.elim0⟩,
    fun _ _ => rfl, fun x hx => ?_⟩, fun h => ?_⟩
  · obtain ⟨i, -⟩ := Set.mem_iUnion.1 hx
    exact i.elim0
  · obtain ⟨i, -⟩ := Set.mem_iUnion.1 hx
    exact i.elim0
  · show (DrawnCurves.corner e + ((-5 : ℝ), (0 : ℝ))).1 < 0
    fin_cases e <;> norm_num [DrawnCurves.corner]
  · rcases x with x | x
    · exact ⟨rfl, rfl⟩
    · exact isEmptyElim x
  · obtain ⟨e, -⟩ := Set.mem_iUnion.1 hx
    exact e.elim0
  · have hm : MovedCircle.link (-5) 0 0 ∈ (MovedCircle.drawn (-5)).link.carrier :=
      Knot.Link.apply_mem_carrier (MovedCircle.link (-5)) 0 0
    exact lt_asymm (hneg _ hm) (h.2.1 _ hm)

/-- The diagram is placed as in the parts: the same circle, with its diagram placed after half a
turn, is not the split union of the circle and the empty link. -/
theorem exists_not_isSplitUnion_turned :
    ∃ Z : DrawnLink, Z.diagram = (MovedCircle.drawn (-5)).diagram ∧
      Z.link.carrier = (MovedCircle.drawn (-5)).link.carrier ∧
      ¬ IsSplitUnion (MovedCircle.drawn (-5)) empty Z :=
  ⟨MovedCircle.turned (-5), rfl, rfl, fun h => MovedCircle.turned_chart_ne (-5)
    (h.2.2.2.2.1 (Set.mem_iUnion.2 ⟨(0 : Fin 4), left_mem_segment ℝ _ _⟩))⟩

/-- A circle is not split from itself: it lies on both sides of the plane. -/
theorem not_isSplitUnion_circle : ¬ IsSplitUnion circle circle circle := by
  rintro ⟨h, h', -⟩
  have hm : Knot.unknot 0 0 ∈ Knot.unknot.carrier := Knot.Link.apply_mem_carrier Knot.unknot 0 0
  exact lt_asymm (h _ hm) (h' _ hm)

/-- The crossings of the left part have the first numbers in a split union. -/
theorem overEdge_of_isSplitUnion {X Y Z : DrawnLink} (h : IsSplitUnion X Y Z)
    (c : Fin X.diagram.numCrossings) (c' : Fin Z.diagram.numCrossings) (hc : (c' : ℕ) = c) :
    Z.diagram.tail (Z.diagram.overEdge c') = X.diagram.tail (X.diagram.overEdge c) := by
  obtain ⟨-, -, -, f, hf, hcross⟩ := h.2.2.2.1
  rw [(hcross (.inl c) c' hc).1]
  exact (hf _).1

/-- The choices on the left part come first too: on two diagrams of one crossing with the choices
`0` and `1` the joint choices at two crossings are `0`, then `1`. -/
theorem isJointState_curl_iff : ∀ (r r' : (Witness.curl true 1 one_pos).State)
    (t : (Witness.overlap 1 1 one_pos one_pos).State), (r 0 : ℕ) = 0 → (r' 0 : ℕ) = 1 →
      (IsJointState r r' t ↔ (t 0 : ℕ) = 0 ∧ (t 1 : ℕ) = 1) := by
  intro r r' t h h'
  refine ⟨fun ht => ⟨(ht (.inl 0) 0 rfl).trans h, (ht (.inr 0) 1 rfl).trans h'⟩, ?_⟩
  rintro ⟨h0, h1⟩ (c | c) d hd <;> obtain rfl := Subsingleton.elim c 0
  · obtain rfl : d = 0 := Fin.ext hd
    exact h0.trans h.symm
  · obtain rfl : d = 1 := Fin.ext hd
    exact h1.trans h'.symm

/-- The parts of a split union lie in the hemispheres of the balls that they are put in. -/
theorem inSplitHemisphere_of_isSplitUnion {X Y Z : DrawnLink} (h : IsSplitUnion X Y Z) :
    (∀ x ∈ X.link.carrier, Lasagna.InSplitHemisphere false
        (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4))) ∧
      ∀ y ∈ Y.link.carrier, Lasagna.InSplitHemisphere true
        (Knot.stereoInv y : EuclideanSpace ℝ (Fin 4)) := by
  have key : ∀ (b : Bool) (x : EuclideanSpace ℝ (Fin 3)),
      0 < (if b then (1 : ℝ) else -1) * x 0 →
        Lasagna.InSplitHemisphere b (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) := by
    intro b x hx
    have hn : 0 < ‖Knot.stereoVec x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (Knot.stereoVec_ne_zero x))
    have hmul := mul_pos hn hx
    show 0 < inner ℝ (Lasagna.splitCentre b) (‖Knot.stereoVec x‖⁻¹ • Knot.stereoVec x)
    rw [inner_smul_right]
    cases b <;>
      simp [Lasagna.splitCentre, Knot.stereoVec, EuclideanSpace.inner_single_left] at hmul ⊢
    all_goals linarith
  exact ⟨fun x hx => key false x (by simpa using h.1 x hx),
    fun y hy => key true y (by simpa using h.2.1 y hy)⟩

/-- The empty links have a straight two-ball diagram, whose right ball has radius a quarter about
`(1/2, 0, 0, 0)`. -/
theorem exists_isStraightSplit :
    ∃ E : Lasagna.Diagram (fun _ : Bool => Lasagna.SphereLink.empty) Lasagna.SphereLink.empty,
      IsStraightSplit E ∧ (E.ball true).toFun !₂[1, 0, 0, 0] = !₂[3 / 4, 0, 0, 0] := by
  have hK : Lasagna.IsVerticalLink Lasagna.SphereLink.empty empty.link :=
    Lasagna.isVerticalLink_empty empty.link rfl
  obtain ⟨E, hE⟩ := exists_isStraightSplit_of_isSplitUnion
    (L := fun _ => Lasagna.SphereLink.empty) isSplitUnion_empty hK hK hK
  refine ⟨E, hE, (hE.1 true _ (by simp [EuclideanSpace.norm_eq, Fin.sum_univ_four])).trans ?_⟩
  ext i
  fin_cases i <;> simp [Lasagna.splitCentre]
  norm_num

/-- **Monoidality**: over a field the homology of a split union is the tensor product of that of
its parts, and the class of foams put side by side is the tensor product of their classes. -/
theorem exists_tensorProduct : ∀ (N : ℕ) (k : Type) [Field k] (X Y Z : DrawnLink),
    IsSplitUnion X Y Z →
    ∃ m : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram →ₗ[k] KhR N k Z.diagram,
      Function.Bijective (TensorProduct.lift m) ∧
      ∀ p q, ∀ x ∈ KhR.part N k X.diagram p, ∀ y ∈ KhR.part N k Y.diagram q, ∀ z,
        IsSplitProduct N k x y z ↔ z = m x y := fun N _ _ X Y Z h =>
  ⟨splitMul N _ h.2.2.2.1, KhovanovStudies.LasagnaKuenneth.bijective_lift_splitMul N h.2.2.2.1
    X.uncoloured Y.uncoloured Z.uncoloured, fun _ _ _ hx _ hy _ =>
    ⟨fun hz => (splitMul_eq N _ h.2.2.2.1 X.uncoloured Y.uncoloured Z.uncoloured hz).symm,
      fun hz => hz ▸ isSplitProduct_splitMul N _ h.2.2.2.1 X.uncoloured Y.uncoloured Z.uncoloured
        hx hy⟩⟩

/-- In an algebra of foam homology over a field the split union of two drawn links has the tensor
product of their modules, by the map of a straight two-ball diagram; there is such a diagram. -/
theorem exists_isStraightSplit_bijective {k : Type} [Field k] {N : ℕ} {A : Lasagna.Theory.{0} k N}
    (hA : IsFoamKhRAlgebra A) {X Y Z : DrawnLink} (hU : IsSplitUnion X Y Z)
    {L : Bool → Lasagna.SphereLink} {T : Lasagna.SphereLink}
    (hX : Lasagna.IsVerticalLink (L false) X.link) (hY : Lasagna.IsVerticalLink (L true) Y.link)
    (hZ : Lasagna.IsVerticalLink T Z.link) :
    ∃ E : Lasagna.Diagram L T, IsStraightSplit E ∧
      ∃ M : (⨁ p : ℤ × ℤ, A.space (L false) p) →ₗ[k] (⨁ p : ℤ × ℤ, A.space (L true) p) →ₗ[k]
          ⨁ p : ℤ × ℤ, A.space T p,
        Function.Bijective (TensorProduct.lift M) ∧
        ∀ (d : Bool → ℤ × ℤ) (v : ∀ b, A.space (L b) (d b)),
          M (DirectSum.of (fun p => A.space (L false) p) (d false) (v false))
              (DirectSum.of (fun p => A.space (L true) p) (d true) (v true)) =
            DirectSum.of (fun p => A.space T p) (E.surface.degree N d) (A.evaluate E d v) := by
  obtain ⟨E, hE⟩ := exists_isStraightSplit_of_isSplitUnion hU hX hY hZ
  obtain ⟨e, h1, h2, h3⟩ := hA
  exact ⟨E, hE, exists_bijective_of_isStraightSplit ⟨h1, h2, h3⟩ hX hY hZ hU hE⟩

/-- **Two circles side by side** have a split union and a straight two-ball diagram; in an algebra
of foam homology over a field the modules have total rank `N` on each of them and `N²` on their
split union, spanned by the values of that diagram. -/
theorem exists_circles :
    ∃ (Z : DrawnLink) (L : Bool → Lasagna.SphereLink) (T : Lasagna.SphereLink)
      (E : Lasagna.Diagram L T), IsSplitUnion (MovedCircle.drawn (-5)) (MovedCircle.drawn 5) Z ∧
      Lasagna.IsVerticalLink (L false) (MovedCircle.drawn (-5)).link ∧
      Lasagna.IsVerticalLink (L true) (MovedCircle.drawn 5).link ∧
      Lasagna.IsVerticalLink T Z.link ∧ IsStraightSplit E ∧
      ∀ (N : ℕ) (k : Type) [Field k] (A : Lasagna.Theory.{0} k N), IsFoamKhRAlgebra A →
        (∀ b, Module.finrank k (⨁ p, A.space (L b) p) = N) ∧
        Module.finrank k (⨁ p, A.space T p) = N * N ∧
        Submodule.span k (Set.range fun q : Σ d : Bool → ℤ × ℤ, ∀ b, A.space (L b) (d b) =>
          DirectSum.of (fun p => A.space T p) (E.surface.degree N q.1)
            (A.evaluate E q.1 q.2)) = ⊤ := by
  obtain ⟨Z, hU⟩ := exists_isSplitUnion_circles
  obtain ⟨⟨K, hK⟩, ⟨K', hK'⟩, ⟨T, hT⟩⟩ := And.intro (exists_isVerticalLink (MovedCircle.drawn (-5)))
    (And.intro (exists_isVerticalLink (MovedCircle.drawn 5)) (exists_isVerticalLink Z))
  let L : Bool → Lasagna.SphereLink := fun b => if b then K' else K
  obtain ⟨E, hE⟩ := exists_isStraightSplit_of_isSplitUnion (L := L) hU hK hK' hT
  refine ⟨Z, L, T, E, hU, hK, hK', hT, hE, fun N k _ A hA => ?_⟩
  have h : ∀ b, Module.finrank k (⨁ p, A.space (L b) p) = N := fun b => by
    cases b
    · exact finrank_space_of_isPlainCircle hA (MovedCircle.isPlainCircle _) hK
    · exact finrank_space_of_isPlainCircle hA (MovedCircle.isPlainCircle _) hK'
  refine ⟨h, (finrank_space_of_isSplitUnion hA hU hK hK' hT).trans
    (congrArg₂ _ (h false) (h true)), ?_⟩
  obtain ⟨e, h1, h2, h3⟩ := hA
  exact spans_of_isStraightSplit ⟨h1, h2, h3⟩ hK hK' hT hU hE

/-- **The empty class is the unit**: its multiples have one product, the product of the factors
times it, and in an algebra of foam homology a straight two-ball diagram of empty links multiplies
some nonzero class of bidegree `(0, 0)` with itself to itself. -/
theorem exists_unit : ∀ (N : ℕ) (k : Type) [CommRing k] [Nontrivial k],
    ∃ u ∈ KhR.part N k empty.diagram (0, 0), u ≠ 0 ∧
      (∀ (a b : k) (z : KhR N k empty.diagram),
        IsSplitProduct N k (a • u) (b • u) z ↔ z = (a * b) • u) ∧
      ∀ A : Lasagna.Theory.{0} k N, IsFoamKhRAlgebra A →
        ∀ E : Lasagna.Diagram (fun _ : Bool => Lasagna.SphereLink.empty) Lasagna.SphereLink.empty,
          IsStraightSplit E → ∃ v : A.space Lasagna.SphereLink.empty (0, 0), v ≠ 0 ∧
            DirectSum.of (fun q => A.space Lasagna.SphereLink.empty q)
                (E.surface.degree N fun _ => (0, 0)) (A.evaluate E (fun _ => (0, 0)) fun _ => v) =
              DirectSum.of (fun q => A.space Lasagna.SphereLink.empty q) (0, 0) v := by
  intro N k _ _
  obtain ⟨w, hw, hw0, hprod⟩ := exists_emptyClass N k
  refine ⟨w, hw, hw0, fun a b z => ⟨fun hz => ?_, fun hz => hz ▸ hprod a b⟩, fun A hA E hE => ?_⟩
  · have hs := isSplitUnion_empty.2.2.2.1
    exact (splitMul_eq N k hs empty.uncoloured empty.uncoloured empty.uncoloured hz).symm.trans
      (splitMul_eq N k hs empty.uncoloured empty.uncoloured empty.uncoloured (hprod a b))
  obtain ⟨e, -, hm, -⟩ := hA
  have hK : Lasagna.IsVerticalLink Lasagna.SphereLink.empty empty.link :=
    Lasagna.isVerticalLink_empty empty.link rfl
  have h0 : (∑ c, empty.diagram.crossingSign c) = 0 := Finset.sum_eq_zero fun c _ => c.elim0
  have hd : framedDegree N empty (0, 0) = (0, 0) := by simp [framedDegree, h0]
  have hw' : w ∈ KhR.part N k empty.diagram (framedDegree N empty (0, 0)) := by rw [hd]; exact hw
  obtain ⟨u, hu⟩ := (e empty _ hK (0, 0)).surjective ⟨w, hw'⟩
  refine ⟨u, fun h => hw0 ?_, ?_⟩
  · rw [h, map_zero] at hu
    exact (congrArg Subtype.val hu).symm
  · have hp := hprod 1 1
    rw [mul_one, one_smul] at hp
    have hz := hm empty empty empty (fun _ => Lasagna.SphereLink.empty) Lasagna.SphereLink.empty
      hK hK hK E isSplitUnion_empty hE (fun _ => (0, 0)) (fun _ => u) w (by rw [hu]; exact hp)
    have key : ∀ (d q : ℤ × ℤ) (y : A.space Lasagna.SphereLink.empty d)
        (x : A.space Lasagna.SphereLink.empty q), d = q →
        (e empty _ hK d y).1 = (e empty _ hK q x).1 →
        DirectSum.of (fun p => A.space Lasagna.SphereLink.empty p) d y =
          DirectSum.of (fun p => A.space Lasagna.SphereLink.empty p) q x := by
      rintro d _ y x rfl h
      rw [(e empty _ hK d).injective (Subtype.ext h)]
    refine key _ _ _ _ ?_ (hz.trans (congrArg Subtype.val hu).symm)
    have hc : E.surface.carrier = ∅ := hE.2.trans (Set.eq_empty_iff_forall_notMem.2 fun x => by
      rintro ⟨b, p, hp, -⟩
      simp at hp)
    have : IsEmpty E.surface.carrier := by rw [hc]; infer_instance
    simp [Lasagna.Surface.degree, AlgebraicTopology.eulerCharacteristic_of_isEmpty]

end monoidality

end FoamCat.LasagnaAlgebraSanity

namespace AdditionalLemmas.LasagnaAlgebraSanity

open scoped Manifold ContDiff
open Metric GlFoam Lasagna Knot FoamCat FoamCat.LasagnaAlgebraSanity DrawnExamples

/-- A surface crosses every sphere that it misses along the empty link. -/
theorem crosses_empty {S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))}
    {b : Ball (Manifold.Orientation.euclidean 4)} (h : Disjoint S.carrier b.image) :
    S.Crosses b SphereLink.empty := by
  refine ⟨?_, fun v hv => hv.elim, ?_⟩
  · have h1 : S.carrier ∩ Set.range b.sphereMap = ∅ := Set.disjoint_iff_inter_eq_empty.1
      (h.mono_right (Set.range_subset_iff.2 fun p =>
        Set.mem_image_of_mem b.toFun (sphere_subset_closedBall p.2)))
    rw [h1]
    simp
  · rintro _ ⟨v, hv, -⟩
    exact hv.elim

variable {k : Type} [CommRing k] {N : ℕ} (A : Lasagna.Theory.{0} k N)

/-- **A ball more.**  A diagram whose input links are empty has the value of the same surface with
one more ball in front, off the surface, that is labelled by the value of the diagram without balls
and surface. -/
theorem of_evaluate_add_ball {κ κ' : Type} [Fintype κ] [LinearOrder κ] [Fintype κ'] [LinearOrder κ']
    {T : SphereLink} (D : Lasagna.Diagram (fun _ : κ => SphereLink.empty) T)
    (D' : Lasagna.Diagram (fun _ : κ' => SphereLink.empty) T) (e : Option κ ≃ κ')
    (he : letI := optionOrder κ; StrictMono e) (hb : ∀ i, D'.ball (e (some i)) = D.ball i)
    (hc : D'.surface.carrier = D.surface.carrier) (hf : D'.surface.frames = D.surface.frames)
    (hn : D'.surface.normal = D.surface.normal) {d : κ → ℤ × ℤ} {d' : κ' → ℤ × ℤ}
    {v : ∀ i, A.space SphereLink.empty (d i)} {v' : ∀ i, A.space SphereLink.empty (d' i)}
    (hv : ∀ i, DirectSum.of (fun q => A.space SphereLink.empty q) (d' (e (some i)))
      (v' (e (some i))) = DirectSum.of (fun q => A.space SphereLink.empty q) (d i) (v i))
    (hu : DirectSum.of (fun q => A.space SphereLink.empty q) (d' (e none)) (v' (e none)) =
      A.unitClass) :
    DirectSum.of (fun q => A.space T q) (D.surface.degree N d) (A.evaluate D d v) =
      DirectSum.of (fun q => A.space T q) (D'.surface.degree N d') (A.evaluate D' d' v') := by
  let := optionOrder κ
  have hdis : Disjoint D.surface.carrier (D'.ball (e none)).image := by
    have := D'.inter_image' (e none)
    rw [hc] at this
    exact Set.disjoint_iff_inter_eq_empty.2 (this.trans (by simp))
  obtain ⟨D₁, D₂, hins, hb₀, hb₂, hc₂, hf₂, hn₂, hc₁, -⟩ := D.exists_insertion_of_crosses_outer
    (D'.ball (e none)) SphereLink.empty (D'.image_subset' _)
    (fun i => hb i ▸ D'.disjoint' (e.injective.ne (Option.some_ne_none i))) (crosses_empty hdis)
  have h₁ : D₁.surface.carrier = ∅ := by
    rw [Set.disjoint_iff_inter_eq_empty.1 hdis] at hc₁
    exact Set.image_eq_empty.1 hc₁
  have hin : ∀ x ∈ D.surface.carrier, x ∉ (D'.ball (e none)).toFun '' Metric.ball 0 1 :=
    fun x hx h => Set.disjoint_left.1 hdis hx (Set.image_mono ball_subset_closedBall h)
  have hcar := A.of_evaluate_eq_of_isCarriedTo D₂ D' (f := Diffeomorph.refl _ _ ∞) (e := e)
    (g := fun _ => Diffeomorph.refl _ _ ∞)
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    (Manifold.Orientation.preserves_diffeomorph_refl _) (by simp [Diffeomorph.coe_refl])
    (fun p _ => rfl) (d := fun i : Option κ =>
      i.elim (D₁.surface.degree N fun e : Empty => e.elim) d) (d' := d')
    (v := fun i => match i with
      | none => A.evaluate D₁ (fun e : Empty => e.elim) fun e => e.elim
      | some j => v j) (v' := v') ?_
  · rw [koszulSign_of_strictMono he, Units.val_one, one_smul] at hcar
    exact (A.of_evaluate_eq_of_insertion_outer D₁ D₂ D hins d v).trans
      ((congrArg _ (congrArg (A.evaluate D₂ _) (funext fun i => by
        rcases i with - | i <;> rfl))).trans hcar.symm)
  · simp only [Diffeomorph.coe_refl, Set.image_id]
    rw [hc₂, hc]
    exact (Set.disjoint_left.2 hin).sdiff_eq_left
  · rw [hf₂, hf, Diffeomorph.coe_refl, tangentMap_id, Prod.map_id, Set.image_id]
    exact Set.ext fun q => ⟨fun h => h.1, fun h =>
      ⟨h, hin _ (D.surface.proj_mem_carrier_of_mem_frames h).1⟩⟩
  · rw [hn₂, hn, Diffeomorph.coe_refl, tangentMap_id, Set.image_id]
    exact Set.ext fun v => ⟨fun h => h.1, fun h =>
      ⟨h, hin _ (D.surface.proj_mem_carrier_of_mem_normal h)⟩⟩
  · rintro (- | i)
    · rw [Diffeomorph.coe_refl, Set.image_id, hb₀]
    · rw [Diffeomorph.coe_refl, Set.image_id, hb₂, hb]
  · rintro (- | i) q
    · rw [hb₀]
      rfl
    · rw [hb₂, hb]
      rfl
  · exact fun _ => Manifold.Orientation.preserves_diffeomorph_refl _
  · rintro (- | i) <;> exact SphereLink.isMappedTo_refl _
  · rintro (- | i)
    · refine hu.trans ((A.of_evaluate_noBalls D₁ h₁).symm.trans (congrArg _ ?_))
      exact (A.transport_refl' _ _ _ _ _).symm
    · exact (hv i).trans (congrArg _ (A.transport_refl' _ _ _ _ _).symm)

/-- Every diagram without balls and surface has the value `unitClass`. -/
theorem of_evaluate_of_isEmpty {κ : Type} [Fintype κ] [LinearOrder κ] [IsEmpty κ]
    (Z : Lasagna.Diagram (fun _ : κ => SphereLink.empty) SphereLink.empty)
    (hZ : Z.surface.carrier = ∅) (d : κ → ℤ × ℤ) (v : ∀ i, A.space SphereLink.empty (d i)) :
    DirectSum.of (fun q => A.space SphereLink.empty q) (Z.surface.degree N d) (A.evaluate Z d v) =
      A.unitClass := by
  obtain ⟨Z', -, hS⟩ := Z.exists_relabel (Equiv.equivOfIsEmpty Empty κ)
    (L' := fun e : Empty => (e.elim : SphereLink)) fun e => e.elim
  have h := A.of_evaluate_eq_of_isCarriedTo Z' Z (f := Diffeomorph.refl _ _ ∞)
    (e := Equiv.equivOfIsEmpty Empty κ) (g := fun _ => Diffeomorph.refl _ _ ∞)
    ⟨by simp [hS, Diffeomorph.coe_refl],
      by rw [hS, Diffeomorph.coe_refl, tangentMap_id, Prod.map_id, Set.image_id],
      by rw [hS, Diffeomorph.coe_refl, tangentMap_id, Set.image_id],
      fun e => e.elim, fun e => e.elim, fun e => e.elim, fun e => e.elim⟩
    (Manifold.Orientation.preserves_diffeomorph_refl _) (by simp [Diffeomorph.coe_refl])
    (fun p _ => rfl) (d := fun e => e.elim) (d' := d) (v := fun e => e.elim) (v' := v)
    fun e => e.elim
  rw [koszulSign_of_subsingleton, Units.val_one, one_smul,
    A.of_evaluate_noBalls Z' (by rw [hS, hZ])] at h
  exact h

/-- Two balls without surface multiply the value of the diagram without balls by itself. -/
theorem of_evaluate_two_balls
    (E : Lasagna.Diagram (fun _ : Bool => SphereLink.empty) SphereLink.empty)
    (hE : E.surface.carrier = ∅) {p : ℤ × ℤ} {u : A.space SphereLink.empty p}
    (hu : DirectSum.of (fun q => A.space SphereLink.empty q) p u = A.unitClass) :
    DirectSum.of (fun q => A.space SphereLink.empty q) (E.surface.degree N fun _ => p)
      (A.evaluate E (fun _ => p) fun _ => u) = A.unitClass := by
  obtain ⟨hf, hn⟩ := Surface.frames_normal_eq_empty hE
  obtain ⟨hf', hn'⟩ := Surface.frames_normal_eq_empty
    (S := (Surface.empty : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) rfl
  let D₀ : Lasagna.Diagram (fun _ : Empty => SphereLink.empty) SphereLink.empty :=
    Diagram.ofBalls (fun _ => rfl) (fun e => e.elim) (fun e => e.elim) fun e => e.elim
  let D₁ : Lasagna.Diagram (fun _ : Unit => SphereLink.empty) SphereLink.empty :=
    Diagram.ofBalls (fun _ => rfl) (fun _ => E.ball true) (fun i j h => absurd rfl h)
      fun _ => E.image_subset' true
  let e₀ : Option Empty ≃ Unit := ⟨fun _ => (), fun _ => none, fun i => match i with
    | none => rfl, fun _ => rfl⟩
  let e₁ : Option Unit ≃ Bool := ⟨fun i => i.isSome, fun b => if b then some () else none,
    fun i => by cases i <;> rfl, fun b => by cases b <;> rfl⟩
  rw [← of_evaluate_add_ball A D₁ E e₁ ?_ (fun _ => rfl) hE (hf.trans hf'.symm) (hn.trans hn'.symm)
    (d := fun _ => p) (v := fun _ => u) (fun _ => rfl) hu,
    ← of_evaluate_add_ball A D₀ D₁ e₀ ?_ (fun e => e.elim) rfl rfl rfl
    (d := fun e => e.elim) (v := fun e => e.elim) (fun e => e.elim) hu]
  · exact of_evaluate_of_isEmpty A D₀ rfl _ _
  · let := optionOrder Empty
    exact fun i j h => absurd (e₀.injective rfl : i = j) h.ne
  · let := optionOrder Unit
    rintro (- | _) (- | _) h
    · exact absurd rfl h.ne
    · exact Bool.false_lt_true
    · exact absurd h (not_lt_bot (α := WithBot Unit))
    · exact absurd rfl h.ne

/-- Equal classes of a link are read as one class of its diagram. -/
theorem coe_eq_of_of_eq {A : Lasagna.Theory.{0} k N} {Y : DrawnLink} {T : SphereLink}
    (e : ∀ p : ℤ × ℤ, A.space T p ≃ₗ[k] KhR.part N k Y.diagram (framedDegree N Y p))
    {d q : ℤ × ℤ} {y : A.space T d} {x : A.space T q}
    (h : DirectSum.of (fun p => A.space T p) d y = DirectSum.of (fun p => A.space T p) q x) :
    (e d y).1 = (e q x).1 := by
  classical
  by_cases hdq : d = q
  · subst hdq
    rw [DirectSum.of_injective d h]
  · have hy : y = 0 := by
      simpa [DirectSum.of_eq_of_ne _ _ _ hdq] using congrArg (· d) h
    have hx : x = 0 := by
      simpa [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hdq)] using (congrArg (· q) h).symm
    subst hy hx
    simp

/-- **Diagrams without balls.**  Over a field there is one class `u ≠ 0` of the empty diagram with
`u u = u`, that of the empty foam.  In an algebra of foam homology it is the value of the diagram
without balls and surface, and the value of a diagram without balls is `f u`, for every movie from
the empty link, with map `f`, that presents its surface. -/
theorem exists_evaluate_noBalls : ∀ (N : ℕ) (k : Type) [Field k],
    ∃ u ∈ KhR.part N k empty.diagram (0, 0), u ≠ 0 ∧ IsSplitProduct N k u u u ∧
      ∀ A : Lasagna.Theory.{0} k N, IsFoamKhRAlgebra A →
        ∀ (Y : DrawnLink) (T : SphereLink), IsVerticalLink T Y.link →
          ∃ e : ∀ p : ℤ × ℤ, A.space T p ≃ₗ[k] KhR.part N k Y.diagram (framedDegree N Y p),
            ∀ (D : Lasagna.Diagram (fun _ : Empty => SphereLink.empty) T)
              (S : LinkCobordism empty.link Y.link)
              (f : KhR N k empty.diagram →ₗ[k] KhR N k Y.diagram),
              D.surface.carrier = radialPoint '' S.surface → OrientsShell D.surface.frames S →
              IsMovieMap N k empty Y S f →
                (e _ (A.evaluate D (fun i => i.elim) fun i => i.elim)).1 = f u := by
  intro N k _
  obtain ⟨w, hw, hw0, hprod⟩ := FurtherNotions.FoamAlgebra.exists_emptyClass N k
  obtain ⟨g, -, -, hgle, -⟩ := RoundCircle.exists_source_generator N k
  have hww := hprod 1 1
  rw [mul_one, one_smul] at hww
  refine ⟨w, hw, hw0, hww, fun A hA Y T hT => ?_⟩
  obtain ⟨e, -, hm, hs⟩ := hA
  have hK : IsVerticalLink SphereLink.empty empty.link := isVerticalLink_empty _ rfl
  refine ⟨e Y T hT, fun D S f hc ho hf => ?_⟩
  obtain ⟨p, u, hu, hp⟩ : ∃ (p : ℤ × ℤ) (u : A.space SphereLink.empty p),
      DirectSum.of (fun q => A.space SphereLink.empty q) p u = A.unitClass ∧ p = (0, 0) := by
    refine ⟨_, _, rfl, ?_⟩
    have : IsEmpty (Diagram.noBalls : Lasagna.Diagram _ _).surface.carrier := by
      rw [Diagram.noBalls_carrier]
      infer_instance
    simp [Surface.degree, AlgebraicTopology.eulerCharacteristic_of_isEmpty]
  have h0 : (∑ c, empty.diagram.crossingSign c) = 0 := Finset.sum_eq_zero fun c _ => c.elim0
  have hd : framedDegree N empty p = (0, 0) := by simp [framedDegree, h0, hp]
  have hw' : w ∈ KhR.part N k empty.diagram (framedDegree N empty p) := hd ▸ hw
  have hval : (e empty _ hK p u).1 = w := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hgle hw)
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1
      (hgle ((congrArg (KhR.part N k empty.diagram) hd).le (e empty _ hK p u).2))
    have ha : a ≠ 0 := fun h => hw0 (h ▸ zero_smul k g)
    have hbw : (e empty _ hK p u).1 = (b / a) • a • g := by
      rw [smul_smul, div_mul_cancel₀ _ ha]
      exact hb.symm
    have hb0 : b / a ≠ 0 := fun h => by
      have hu0 : (e empty _ hK p u).1 = 0 := hbw.trans (h ▸ zero_smul k (a • g))
      refine A.unitClass_ne_zero (p := p) (x := (e empty _ hK p).symm ⟨_, hw'⟩)
        (fun hx => hw0 ?_) ?_
      · exact congrArg Subtype.val ((e empty _ hK p).symm.map_eq_zero_iff.1 hx)
      · rw [← hu, (e empty _ hK p).map_eq_zero_iff.1 (Subtype.ext hu0), map_zero]
    obtain ⟨E, hE, -⟩ := exists_isStraightSplit
    have hcE : E.surface.carrier = ∅ := hE.2.trans (Set.eq_empty_iff_forall_notMem.2 fun x => by
      rintro ⟨b, p, hp, -⟩
      simp at hp)
    have h₁ := coe_eq_of_of_eq (e empty _ hK) ((of_evaluate_two_balls A E hcE hu).trans hu.symm)
    have h₂ := hm empty empty empty (fun _ => SphereLink.empty) SphereLink.empty hK hK hK E
      isSplitUnion_empty hE (fun _ => p) (fun _ => u) _ (by rw [hbw]; exact hprod _ _)
    rw [h₂, hbw] at h₁
    have h₃ := smul_left_injective k hw0 h₁
    rw [hbw, mul_left_cancel₀ hb0 (h₃.trans (mul_one _).symm), one_smul]
  have hdis : ∀ x ∈ D.surface.carrier, 1 / 2 < ‖x‖ := by
    rw [hc]
    rintro _ ⟨⟨x, t⟩, ⟨hx, h₀, h₁⟩, rfl⟩
    dsimp only at h₀ h₁
    obtain ⟨ε, hε, h⟩ := S.bottom'
    have ht : t ≠ 0 := by
      rintro rfl
      obtain ⟨i, -⟩ := Set.mem_iUnion.1 (((h 0 hε).1 x).1 hx)
      exact i.elim0
    have hn : ‖radialPoint (x, t)‖ = (1 + t) / 2 := by
      rw [radialPoint, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg (by positivity)]
    rw [hn]
    linarith [h₀.lt_of_ne' ht]
  have him : ∀ x ∈ (Ball.affine 0 (1 / 2) one_half_pos).image, ‖x‖ ≤ 1 / 2 := by
    rintro _ ⟨p, hp, rfl⟩
    simp only [Ball.affine, zero_add, norm_smul, Real.norm_of_nonneg one_half_pos.le]
    linarith [mem_closedBall_zero_iff.1 hp]
  have hd' : Disjoint D.surface.carrier (Ball.affine 0 (1 / 2) one_half_pos).image :=
    Set.disjoint_left.2 fun x hx hx' => absurd (him x hx') (hdis x hx).not_ge
  let D' : Lasagna.Diagram (fun _ : Unit => SphereLink.empty) T :=
    { ball _ := Ball.affine 0 (1 / 2) one_half_pos
      surface := D.surface
      disjoint' i j h := absurd rfl h
      inter_image' _ := (Set.disjoint_iff_inter_eq_empty.1 hd').trans (by simp)
      crosses' _ := crosses_empty hd'
      image_subset' _ x hx := mem_ball_zero_iff.2 (by linarith [him x hx])
      carrier_subset' := D.carrier_subset'
      crosses_standard' := D.crosses_standard'
      boundary_eq' := by
        rw [D.boundary_eq']
        simp [SphereLink.empty] }
  let e₀ : Option Empty ≃ Unit := ⟨fun _ => (), fun _ => none, fun i => match i with
    | none => rfl, fun _ => rfl⟩
  have h₁ := of_evaluate_add_ball A D D' e₀ ?_ (fun i => i.elim) rfl rfl rfl
    (d := fun i => i.elim) (v := fun i => i.elim) (d' := fun _ => p) (v' := fun _ => u)
    (fun i => i.elim) hu
  · rw [coe_eq_of_of_eq (e Y T hT) h₁, ← hval]
    exact hs empty Y SphereLink.empty T hK hT S f D'
      ⟨⟨fun x _ => by simp [D', Ball.affine], hc⟩, ho⟩ hf p u
  · let := optionOrder Empty
    exact fun i j h => absurd (e₀.injective rfl : i = j) h.ne

end AdditionalLemmas.LasagnaAlgebraSanity

end
