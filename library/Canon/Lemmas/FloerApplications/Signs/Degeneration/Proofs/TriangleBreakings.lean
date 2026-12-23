/-
Lemmas only: the signs of the configurations over a class of index one of any multiplicity.
-/
import Canon.Lemmas.FloerApplications.Signs.Degeneration.TriangleConfigurations
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.FirstVertexSigned
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.MiddleVertexSigned
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.SignedBreakings
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.SignedEndsAssembly
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.TopVertexEvaluations
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Proofs.ClassParity
import Canon.Lemmas.FloerApplications.Signs.Translate.OrientedIso
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.SignedEndsAssembly.Basic

/-!
# Signed configurations over any class of index one

At regular paths and a regular family, a class of index one whose triangles have bounded charts
loses at most one disc of index one, which leaves a triangle of index zero, whatever the
multiplicities at the basepoints.  The configurations are glued with their signs, read in the
coordinates of sign one, so where they are finitely many these signs add up to zero.

## Main results

* `FarFloer.Signs.Degeneration.classConfigurationSign_eq_one_or`: each configuration has a sign.
* `FarFloer.Signs.Degeneration.finsum_classConfigurationSign_eq_zero`: the sum over a class is
  zero.
-/

open Set Metric Filter HeegaardFloer Manifold3 FloerAnalysis
open FarFloer.ContactIndependence (TriangleOrientation)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FarFloer.Signs.Degeneration

variable {n : ℕ} {N : MultiDiagram n} (Δ : MultiAnalyticData N) {i j l : Fin n} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin n → Fin n → N.PathOn} (hJij : Δ.IsRegularPath p i j hij (J i j))
  (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))
  {K : N.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)
  {oab : CoherentOrientation {P | (Δ.pairData i j hij).IsPath P}
    (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))}
  {obc : CoherentOrientation {P | (Δ.pairData j l hjl).IsPath P}
    (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l))}
  {oac : CoherentOrientation {P | (Δ.pairData i l hil).IsPath P}
    (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l))}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))}
  {G : Set (N.Generator i j)} (o : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G)
  (hK𝒦 : K ∈ 𝒦)
include hp hp' hJij hJjl hJil

/-- The counted discs and triangles of a configuration of any multiplicity have signs. -/
theorem classConfigurationSign_eq_one_or (hK : Δ.IsRegularFamily p J i j l K) (hK𝒦 : K ∈ 𝒦)
    {x : N.Generator i j} {y : N.Generator j l} {v : N.Generator i l}
    (t : MinusTriangle.Configurations (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
      (J i j) (J j l) (J i l) K x y v) :
    classConfigurationSign o K t = 1 ∨ classConfigurationSign o K t = -1 := by
  have hunit : ∀ {m : ℤ}, m = 1 ∨ m = -1 ↔ IsUnit m := Int.isUnit_iff.symm
  have hd : ∀ {a b : Fin n} (hab : a ≠ b) {P : N.PathOn}, Δ.IsRegularPath p a b hab P →
      ∀ (os : CoherentOrientation {Q | (Δ.pairData a b hab).IsPath Q}
        (torus (range ∘ N.curve a)) (torus (range ∘ N.curve b))) {q q' : N.Generator a b}
        (O : MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk (range ∘ N.curve a)
          (range ∘ N.curve b) P q.1 q'.1),
      IsUnit (os.diskSign (x := q) (y := q') P O.1.1 O.2.1) :=
    fun {a b} hab {P} hP os {q q'} O => hunit.1 <|
    diskSign_eq_one_or_of_isRegularDisc (Δ.pairData a b hab) hp hp' (fun _ h => h) os hP.path
      O.1.2 (fun u hu => hP.regular hP.path q q' u
        (TR.mem_moduliSpace_iff_isDisc (A := Δ.pairData a b hab) (J := ⟨P, hP.path⟩)
          |>.1 hu).1
        (GLUA.exists_ne_of_isMaslovIndex (N.isCurveFamily_curve a) (N.isCurveFamily_curve b)
          (N.transverse a b hab) q.2 O.1.2 one_ne_zero hu.2.1 hu.2.2.1)) O.2.2
  have hA : ∀ {a : N.Generator i j} {b : N.Generator j l} {c : N.Generator i l}
      (A : MinusTriangle.RigidTriangles (range ∘ N.curve i) (range ∘ N.curve j)
        (range ∘ N.curve l) K a.1 b.1 c.1),
      IsUnit (o.triangleSign (x := a) (y := b) (v := c) K A.1.1 A.2.1) := fun {a b c} A =>
    hunit.1 (triangleSign_eq_one_or o (exists_hasTriangleSign_of_isRegularFamily Δ hij hjl hil hp
      hp' hJij hJjl hJil hK o hK𝒦 A.1.2 A.2.2))
  refine hunit.2 ?_
  rcases t with ((⟨q, O, A⟩ | ⟨q, O, A⟩) | ⟨q, A, O⟩) <;>
    simp only [classConfigurationSign, configurationSign]
  · exact (hd hij hJij oab O).mul (hA A)
  · exact (isUnit_one.neg.pow _).mul ((hd hjl hJjl obc O).mul (hA A))
  · exact ((hA A).mul (hd hil hJil oac O)).neg

include hK hK𝒦

/-- **The signs over a class.**  When the triangles of a class of index one have bounded charts
and the configurations over it are finitely many, their signs add up to zero. -/
theorem finsum_classConfigurationSign_eq_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {e : SymmetricProductSpace N.Surface N.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin N.d → ℂ) (torus (range ∘ N.curve b))
      (torus (range ∘ N.curve a)) e)
    {x : N.Generator i j} {y : N.Generator j l} {v : N.Generator i l} {k : N.TriClass x y v}
    (hk : IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) k 1)
    [Finite {t // MinusTriangle.glue (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
      (J i j) (J j l) (J i l) K x y v t = k}]
    (hcharts : ∀ u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d),
      (∀ m, u m ∈ triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K k) → ∃ T' A' : ℝ,
      IsBoundedChart (torus (range ∘ N.curve j)) (torus (range ∘ N.curve i)) e 1 (-1) lowerDomain
          T' A' (fun _ => K) K (J i j) u ∧
        IsBoundedChart (torus (range ∘ N.curve l)) (torus (range ∘ N.curve j)) e circleNegI (-1)
          cornerDomain T' A' (fun _ => K) K (J j l) u ∧
        IsBoundedChart (torus (range ∘ N.curve l)) (torus (range ∘ N.curve i)) e 1 1 upperDomain
          T' A' (fun _ => K) K (J i l) u) :
    ∑ᶠ t : {t // MinusTriangle.glue (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
      (J i j) (J j l) (J i l) K x y v t = k}, classConfigurationSign o K t.1 = 0 := by
  classical
  have : CompactSpace (SymmetricProductSpace N.Surface N.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨hreg, T, hT, hfam⟩ := id hK
  have hindex := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholmIndex hij hjl hil hJij.path hJjl.path hJil.path hp hp' T
  have ha := N.isCurveFamily_curve i
  have hb := N.isCurveFamily_curve j
  have hc := N.isCurveFamily_curve l
  have hab := N.transverse i j hij
  have hbc := N.transverse j l hjl
  have hac := N.transverse i l hil
  have hnd := fun q => N.notMem_torus_of_mem (p := q) hij hjl hil
  -- one disc of each orbit
  choose r₁ hr₁ hr₁' using fun (q q' : N.Generator i j) (O : MinusDifferential.IndexOneDiscs
    SymmetricProductSpace.mk (range ∘ N.curve i) (range ∘ N.curve j) (J i j) q.1 q'.1) => O.2.2
  choose r₂ hr₂ hr₂' using fun (q q' : N.Generator j l) (O : MinusDifferential.IndexOneDiscs
    SymmetricProductSpace.mk (range ∘ N.curve j) (range ∘ N.curve l) (J j l) q.1 q'.1) => O.2.2
  choose r₃ hr₃ hr₃' using fun (q q' : N.Generator i l) (O : MinusDifferential.IndexOneDiscs
    SymmetricProductSpace.mk (range ∘ N.curve i) (range ∘ N.curve l) (J i l) q.1 q'.1) => O.2.2
  let vert : MinusTriangle.Configurations (range ∘ N.curve i) (range ∘ N.curve j)
      (range ∘ N.curve l) (J i j) (J j l) (J i l) K x y v → Fin 3 :=
    Sum.elim (Sum.elim (fun _ => 2) fun _ => 1) fun _ => 0
  let pt : MinusTriangle.Configurations (range ∘ N.curve i) (range ∘ N.curve j)
      (range ∘ N.curve l) (J i j) (J j l) (J i l) K x y v →
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d) :=
    Sum.elim (Sum.elim (fun t => t.2.2.2.1) fun t => t.2.2.2.1) fun t => t.2.1.2.1
  let dsc : MinusTriangle.Configurations (range ∘ N.curve i) (range ∘ N.curve j)
      (range ∘ N.curve l) (J i j) (J j l) (J i l) K x y v →
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d) :=
    Sum.elim (Sum.elim (fun t => Duality.halfTurn (r₁ x t.1 t.2.1))
      fun t => Duality.halfTurn (r₂ y t.1 t.2.1)) fun t => r₃ t.1 v t.2.2
  have hspec : ∀ t, pt t (vertexPoint (vert t - 1)) = ![v.1, y.1, x.1] (vert t - 1) ∧
      pt t (vertexPoint (vert t - 1)) ≠ pt t (vertexPoint (vert t)) ∧
      dsc t (vertexPoint 2) = pt t (vertexPoint (vert t)) ∧
      dsc t (vertexPoint 0) = ![v.1, y.1, x.1] (vert t) ∧
      ∃ c c', dsc t c ≠ dsc t c' := by
    have hturn : ∀ {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)},
        (∃ c c', f c ≠ f c') → ∃ c c', Duality.halfTurn f c ≠ Duality.halfTurn f c' :=
      fun {f} ⟨c, c', h⟩ => ⟨Duality.negDisk c, Duality.negDisk c', fun h' =>
        h ((congrArg f (Subtype.ext (neg_neg (c : ℂ)).symm)).trans
          (h'.trans (congrArg f (Subtype.ext (neg_neg (c' : ℂ))))))⟩
    rintro ((⟨q, O, ψ, a, hA⟩ | ⟨q, O, ψ, a, hA⟩) | ⟨q, ⟨ψ, a, hA⟩, O⟩) <;>
      obtain ⟨hU, -⟩ := id hA
    · obtain ⟨-, hD, hq, -⟩ := hr₁ x q O
      exact ⟨hU.apply_vertexPoint _, hU.apply_vertexPoint_ne hnd _,
        ((Duality.isWhitneyDisk_halfTurn hD).1 _ rfl).trans (hU.apply_vertexPoint 2).symm,
        (Duality.isWhitneyDisk_halfTurn hD).2.1 _ rfl,
        hturn (GLUA.exists_ne_of_isMaslovIndex ha hb hab x.2
          (show IsMaslovIndex (range ∘ N.curve i) (range ∘ N.curve j) O.1.1 1 from O.1.2)
          one_ne_zero hD hq)⟩
    · obtain ⟨-, hD, hq, -⟩ := hr₂ y q O
      exact ⟨hU.apply_vertexPoint _, hU.apply_vertexPoint_ne hnd _,
        ((Duality.isWhitneyDisk_halfTurn hD).1 _ rfl).trans (hU.apply_vertexPoint 1).symm,
        (Duality.isWhitneyDisk_halfTurn hD).2.1 _ rfl,
        hturn (GLUA.exists_ne_of_isMaslovIndex hb hc hbc y.2
          (show IsMaslovIndex (range ∘ N.curve j) (range ∘ N.curve l) O.1.1 1 from O.1.2)
          one_ne_zero hD hq)⟩
    · obtain ⟨-, hD, hq, -⟩ := hr₃ q v O
      exact ⟨hU.apply_vertexPoint _, hU.apply_vertexPoint_ne hnd _,
        (hD.1 _ rfl).trans (hU.apply_vertexPoint 0).symm, hD.2.1 _ rfl,
        GLUA.exists_ne_of_isMaslovIndex ha hc hac q.2
          (show IsMaslovIndex (range ∘ N.curve i) (range ∘ N.curve l) O.1.1 1 from O.1.2)
          one_ne_zero hD hq⟩
  have hne : ∀ t, (∃ s r, pt t (vertexReading (vert t) s r) ≠ pt t (vertexPoint (vert t - 1))) ∧
      ∃ s r, dsc t (GLUB.stripPointIn s r) ≠ dsc t (vertexPoint 0) := fun t => by
    obtain ⟨R, hR⟩ := (hasLimits_vertexReading (pt t) (vert t)).atTop _
      (dist_pos.2 (hspec t).2.1)
    exact ⟨⟨0, R, fun h => lt_irrefl _ (h ▸ hR 0 R le_rfl)⟩,
      GLUB.exists_stripCurve_ne (e := id) Function.injective_id (hspec t).2.2.2.2 _⟩
  have hglue : ∀ t : {t // MinusTriangle.glue (range ∘ N.curve i) (range ∘ N.curve j)
        (range ∘ N.curve l) (J i j) (J j l) (J i l) K x y v t = k},
      IsGluedWithSign (Subtype.val : triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K k →
          C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d))
        (vert t.1) (pt t.1) (dsc t.1) (positiveTriangleCoordinates o p K k Subtype.val)
        (classConfigurationSign o K t.1) := by
    rintro ⟨(⟨q, O, ⟨c, hc0⟩, a⟩ | ⟨q, O, ⟨c, hc0⟩, a⟩) | ⟨q, ⟨⟨c, hc0⟩, a⟩, O⟩, rfl⟩
    · exact isGluedWithSign_first Δ hij hjl hil hp hp' hJij hJjl hJil hK he o hK𝒦 hc0 a.2 O.1.2
        (hr₁ x q O) O.2.2 (hr₁' x q O ▸ IsTranslate.refl _) hk
        ⟨(hspec (.inl (.inl ⟨q, O, ⟨c, hc0⟩, a⟩))).2.2.1,
          hne (.inl (.inl ⟨q, O, ⟨c, hc0⟩, a⟩))⟩
    · exact isGluedWithSign_middle Δ hij hjl hil hp hp' hJij hJjl hJil hK he o hK𝒦 hc0
        a.2 O.1.2 (hr₂ y q O) O.2.2 (hr₂' y q O ▸ IsTranslate.refl _) hk
        (hne (.inl (.inr ⟨q, O, ⟨c, hc0⟩, a⟩)))
    · exact isGluedWithSign_top Δ hij hjl hil hp hp' hJij hJjl hJil hK he o hK𝒦 hc0 a.2 O.1.2
        (hr₃ q v O) O.2.2 (hr₃' q v O ▸ IsTranslate.refl _) hk
        (hne (.inr ⟨q, ⟨⟨c, hc0⟩, a⟩, O⟩))
  choose Φ hΦ hex huniq' hdir using hglue
  refine sum_sign_eq_zero_of_configurations (A := triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K k)
    (ev := Subtype.val) (fun a => exists_chart_triangleModuli Δ hij hjl hil hp hp' hJij hJjl hJil
      hK he hk a) continuous_subtype_val
    (k := fun t => vert t.1) (U := fun t => pt t.1) (D := fun t => dsc t.1)
    (fun t => (hne t.1).1) (fun t a => ?_) (fun t => (hspec t.1).2.2.1) (fun t a => ?_)
    (fun t => (hspec t.1).2.2.2.2) (fun t t' hk' hU' _ hτ => ?_) hΦ hex huniq' (fun w => ?_)
    (isOrientingFamily_triangleModuli Δ hij hjl hil hp hp' hJij.path hJjl.path hJil.path hfam he o
      hK𝒦 hreg k hk)
    (fun t => classConfigurationSign_eq_one_or Δ hij hjl hil hp hp' hJij hJjl hJil o hK hK𝒦 t.1)
    hdir
  · rw [(hspec t.1).1, a.2.fst.apply_vertexPoint]
  · rw [(hspec t.1).2.2.2.1, a.2.fst.apply_vertexPoint]
  · obtain ⟨τ, hτ⟩ := hτ
    have hF := GLUB.isTranslate_of_stripCurve_eq (e := id) Function.injective_id hτ
    refine Subtype.ext ?_
    revert hk' hU' hF
    rcases t.1 with ((⟨q, O, ⟨c, hc0⟩, a⟩ | ⟨q, O, ⟨c, hc0⟩, a⟩) | ⟨q, ⟨⟨c, hc0⟩, a⟩, O⟩) <;>
      rcases t'.1 with ((⟨q', O', ⟨c', hc0'⟩, a'⟩ | ⟨q', O', ⟨c', hc0'⟩, a'⟩) |
        ⟨q', ⟨⟨c', hc0'⟩, a'⟩, O'⟩) <;>
      simp only [vert, pt, dsc, Sum.elim_inl, Sum.elim_inr, Fin.reduceEq, false_implies,
        true_implies] <;>
      intro hU' hF
    · obtain rfl : q = q' := Subtype.ext (((a.2.fst.apply_vertexPoint 2).symm.trans
        (DFunLike.congr_fun hU' _)).trans (a'.2.fst.apply_vertexPoint 2))
      have hF' := Duality.isTranslate_halfTurn hF
      rw [Duality.halfTurn_halfTurn, Duality.halfTurn_halfTurn] at hF'
      obtain rfl := MinusDifferential.indexOneDiscs_eq_of_isTranslate
        ⟨hr₁ x q O, hr₁' x q O⟩ ⟨hr₁ x q O', hr₁' x q O'⟩ hF'
      obtain ⟨u, hu⟩ := a
      obtain ⟨u', hu'⟩ := a'
      obtain rfl : u = u' := hU'
      obtain rfl : c = c' := hu.snd.1.symm.trans hu'.snd.1
      rfl
    · obtain rfl : q = q' := Subtype.ext (((a.2.fst.apply_vertexPoint 1).symm.trans
        (DFunLike.congr_fun hU' _)).trans (a'.2.fst.apply_vertexPoint 1))
      have hF' := Duality.isTranslate_halfTurn hF
      rw [Duality.halfTurn_halfTurn, Duality.halfTurn_halfTurn] at hF'
      obtain rfl := MinusDifferential.indexOneDiscs_eq_of_isTranslate
        ⟨hr₂ y q O, hr₂' y q O⟩ ⟨hr₂ y q O', hr₂' y q O'⟩ hF'
      obtain ⟨u, hu⟩ := a
      obtain ⟨u', hu'⟩ := a'
      obtain rfl : u = u' := hU'
      obtain rfl : c = c' := hu.snd.1.symm.trans hu'.snd.1
      rfl
    · obtain rfl : q = q' := Subtype.ext (((a.2.fst.apply_vertexPoint 0).symm.trans
        (DFunLike.congr_fun hU' _)).trans (a'.2.fst.apply_vertexPoint 0))
      obtain rfl := MinusDifferential.indexOneDiscs_eq_of_isTranslate
        ⟨hr₃ q v O, hr₃' q v O⟩ ⟨hr₃ q v O', hr₃' q v O'⟩ hF
      obtain ⟨u, hu⟩ := a
      obtain ⟨u', hu'⟩ := a'
      obtain rfl : u = u' := hU'
      obtain rfl : c = c' := hu.snd.1.symm.trans hu'.snd.1
      rfl
  -- a sequence without limit breaks once
  obtain ⟨T', A', h₁, h₂, h₃⟩ := hcharts (fun m => (w m).1) fun m => (w m).2
  have hpab := hJij.hasPositiveIndex hp hp'
  have hpbc := hJjl.hasPositiveIndex hp hp'
  have hpac := hJil.hasPositiveIndex hp hp'
  have huniq : ∀ {q : N.Generator i j} {q' : N.Generator j l} {m : N.Generator i l}
      (c : N.TriClass q q' m), ∃! μ,
        IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) c μ :=
    fun c => Polygon.existsUnique_isTriangleIndex ha hb hc hab hbc hac c
  have hzero : ∀ {q : N.Generator i j} {q' : N.Generator j l} {m : N.Generator i l}
      (c : N.TriClass q q' m), (triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K c).Nonempty →
      N.IndexAtLeast c 0 := fun c h => by
    obtain ⟨μ, hμ, -⟩ := huniq c
    exact ⟨μ, hμ, Δ.index_nonneg_of_mem_regular hij hjl hil hindex hK hJij
      hJjl hJil h hμ⟩
  obtain ⟨φ, hφ, halt⟩ := N.exists_subseq_tendsto_or_breaking_once hij hjl hil
    (fun m => (w m).2)
    (fun z hz => (hfam.2.1 z (mem_puncturedTriangle_of_mem_ball hz)).1.2.1.1 0
      ⟨le_rfl, zero_le_one⟩)
    hJij.path.1 hJjl.path.1 hJil.path.1 he h₁ h₂ h₃
    (fun b _ _ _ c => N.IndexAtLeast c (b : ℤ))
    (fun _ _ _ c h => Nat.cast_zero (R := ℤ) ▸ hzero c h)
    (fun b _ _ _ _ _ _ hd h => Nat.cast_succ (R := ℤ) b ▸ h.spliceFirst hij hjl hil hpab hd)
    (fun b _ _ _ _ _ _ hd h => Nat.cast_succ (R := ℤ) b ▸ h.spliceSecond hij hjl hil hpbc hd)
    (fun b _ _ _ _ _ _ hd h => Nat.cast_succ (R := ℤ) b ▸ h.spliceThird hij hjl hil hpac hd)
    (fun b hb' => by
      obtain ⟨ν, hν, hle⟩ := hb'
      obtain rfl : ν = 1 := (huniq k).unique hν hk
      exact_mod_cast hle)
  rcases halt with ⟨U, hU, hlim⟩ | ⟨q, d, c, w', hw', U, hU, ⟨z, hz⟩, hsp, hnear⟩ |
    ⟨q, d, c, w', hw', U, hU, ⟨z, hz⟩, hsp, hnear⟩ | ⟨q, d, c, w', hw', U, hU, ⟨z, hz⟩, hsp, hnear⟩
  · exact Or.inl ⟨⟨U, hU⟩, φ, hφ, tendsto_subtype_rng.2 hlim⟩
  · obtain ⟨ρ, hρ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab d
    obtain ⟨ν, hν, hν0⟩ := hzero c ⟨U, hU⟩
    have hρ1 := hpab _ _ d w' hw' (exists_apply_ne_apply (Or.inr hw'.2.choose.2.1) ⟨z, hz⟩) ρ hρ
    have hsum : ρ + ν = 1 := (huniq k).unique
      (hsp ▸ Polygon.isTriangleIndex_spliceFirst ha hb hc hab hbc hac hρ hν) hk
    obtain rfl : ν = 0 := by omega
    obtain rfl : ρ = 1 := by omega
    let O : MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk (range ∘ N.curve i)
        (range ∘ N.curve j) (J i j) x.1 q.1 :=
      ⟨⟨d, hρ⟩, ⟨{w'' | IsTranslate w' w''}, w', hw', rfl⟩⟩
    exact Or.inr ⟨⟨.inl (.inl ⟨q, O, ⟨⟨c, hν⟩, ⟨U, hU⟩⟩⟩), hsp⟩, φ, hφ, fun ε hε =>
      eventually_isNearVertex_of_isTranslate (Duality.isTranslate_halfTurn
        (show r₁ x q O ∈ {w'' | IsTranslate w' w''} from
          show r₁ x q O ∈ (O.2 : Set _) from by rw [hr₁' x q O]; exact IsTranslate.refl _))
        hnear hε⟩
  · obtain ⟨ρ, hρ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hb hc hbc d
    obtain ⟨ν, hν, hν0⟩ := hzero c ⟨U, hU⟩
    have hρ1 := hpbc _ _ d w' hw' (exists_apply_ne_apply (Or.inr hw'.2.choose.2.1) ⟨z, hz⟩) ρ hρ
    have hsum : ρ + ν = 1 := (huniq k).unique
      (hsp ▸ Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hρ hν) hk
    obtain rfl : ν = 0 := by omega
    obtain rfl : ρ = 1 := by omega
    let O : MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk (range ∘ N.curve j)
        (range ∘ N.curve l) (J j l) y.1 q.1 :=
      ⟨⟨d, hρ⟩, ⟨{w'' | IsTranslate w' w''}, w', hw', rfl⟩⟩
    exact Or.inr ⟨⟨.inl (.inr ⟨q, O, ⟨⟨c, hν⟩, ⟨U, hU⟩⟩⟩), hsp⟩, φ, hφ, fun ε hε =>
      eventually_isNearVertex_of_isTranslate (Duality.isTranslate_halfTurn
        (show r₂ y q O ∈ {w'' | IsTranslate w' w''} from
          show r₂ y q O ∈ (O.2 : Set _) from by rw [hr₂' y q O]; exact IsTranslate.refl _))
        hnear hε⟩
  · obtain ⟨ρ, hρ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hc hac d
    obtain ⟨ν, hν, hν0⟩ := hzero c ⟨U, hU⟩
    have hρ1 := hpac _ _ d w' hw' (exists_apply_ne_apply (Or.inl hw'.2.choose.1) ⟨z, hz⟩) ρ hρ
    have hsum : ν + ρ = 1 := (huniq k).unique
      (hsp ▸ Polygon.isTriangleIndex_spliceThird ha hb hc hab hbc hac hν hρ) hk
    obtain rfl : ν = 0 := by omega
    obtain rfl : ρ = 1 := by omega
    let O : MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk (range ∘ N.curve i)
        (range ∘ N.curve l) (J i l) q.1 v.1 :=
      ⟨⟨d, hρ⟩, ⟨{w'' | IsTranslate w' w''}, w', hw', rfl⟩⟩
    exact Or.inr ⟨⟨.inr ⟨q, ⟨⟨c, hν⟩, ⟨U, hU⟩⟩, O⟩, hsp⟩, φ, hφ, fun ε hε =>
      eventually_isNearVertex_of_isTranslate
        (show r₃ q v O ∈ {w'' | IsTranslate w' w''} from
          show r₃ q v O ∈ (O.2 : Set _) from by rw [hr₃' q v O]; exact IsTranslate.refl _)
        hnear hε⟩

end FarFloer.Signs.Degeneration

end
