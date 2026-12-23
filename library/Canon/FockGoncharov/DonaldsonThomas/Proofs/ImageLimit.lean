import Canon.FockGoncharov.DonaldsonThomas.Proofs.Specialisation
import Canon.FockGoncharov.DonaldsonThomas.Proofs.SystemRun
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.DualCoordinates
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.CornerImage
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.FrameLimit

/-!
# The limits of the coordinates of the image under rotation, Weyl group and duality

Suppose that a run of mutations gives the coordinates of the images of the rotation of the special
points, the longest element at the punctures and duality.  Near a point whose coordinates are zero
outside one triangle, the coordinates of the image in it tend to the vertex functions of the dual
of the rotated triangle; near one whose coordinates are zero outside one quadrilateral, those on
its diagonal tend to the edge functions of the dual of the rotated quadrilateral.

## Main statements

* `GarsideBaxter.DonaldsonThomas.tendsto_run_faceVertex`: the limit inside a triangle.
* `GarsideBaxter.DonaldsonThomas.tendsto_run_sideVertex`: the limit on an edge.
-/

open Cluster Surface FockGoncharov MvPolynomial Filter Topology
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

universe u

variable {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M} {F E : Type*}
  {T : IdealTriangulation ↥((P : Set M)ᶜ) F E}

/-- The weights moved by a rotation of the corners. -/
def rotateIndex (k : Fin 3) (w : TripleIndex m) : TripleIndex m :=
  ⟨fun i => w.1 (i - k), by
    obtain ⟨hs, hpos⟩ := Finset.mem_filter.1 w.2
    exact Finset.mem_filter.2 ⟨Finset.Nat.mem_antidiagonalTuple.2
      ((Fintype.sum_equiv (Equiv.subRight k) _ _ fun i => rfl).trans
        (Finset.Nat.mem_antidiagonalTuple.1 hs)), fun i => hpos _⟩⟩

/-- The coordinate of the turned triple of a side is that of the face at the rotated index. -/
theorem vertexCoordinate_sideTriple {K : Type*} [Field K] (G : F → Fin 3 → Flag K m) (f : F)
    (k : Fin 3) (w : TripleIndex m) :
    vertexCoordinate (sideTriple G (f, k)) w.1 = vertexCoordinate (G f) (rotateIndex k w).1 := by
  obtain ⟨hs, hpos⟩ := Finset.mem_filter.1 w.2
  rw [Finset.Nat.mem_antidiagonalTuple] at hs
  exact vertexCoordinate_rotate (G f) k ((Fin.sum_univ_three _).symm.trans hs) hpos

/-- A vertex inside a face is on no side. -/
theorem innerFaceVertex_ne_innerSideVertex (f : F) (w : TripleIndex m) (q : F × Fin 3)
    (hq : ∃ q', T.IsMate q q') {a : ℕ} (ha : 0 < a) (ham : a < m) :
    innerFaceVertex T f w ≠ innerSideVertex T q hq ha ham := fun h => by
  have hpos := (Finset.mem_filter.1 w.2).2
  rcases (mk_eq_mk_iff T).1 (Subtype.ext_iff.1 h) with e | ⟨k, -, -, -, hk, -⟩
  · have := congrArg (fun c => faceWeight c.2 (q.2 + 2)) e
    simp only [faceWeight_weightVertex, sideWeight_add_two] at this
    exact hpos _ this
  · exact hpos _ (by simpa using hk)

/-- A vertex on a glued side is on that side and on its mate alone. -/
theorem eq_or_isMate_of_innerSideVertex_eq {q q' : F × Fin 3} {hq : ∃ p, T.IsMate q p}
    {hq' : ∃ p, T.IsMate q' p} {a b : ℕ} {ha : 0 < a} {ham : a < m} {hb : 0 < b} {hbm : b < m}
    (h : innerSideVertex T q hq ha ham = innerSideVertex T q' hq' hb hbm) :
    q = q' ∨ T.IsMate q q' := by
  rcases (mk_eq_mk_iff T).1 (Subtype.ext_iff.1 h) with e | ⟨k, l, hne, hs, hk, hl, -, -⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 e
    refine .inl (Prod.ext h1 ?_)
    have := congrArg (fun p => faceWeight p (q.2 + 2)) h2
    simp only [faceWeight_weightVertex, sideWeight_add_two] at this
    rw [sideWeight] at this
    split_ifs at this with h3 h4
    · omega
    · omega
    · revert h3 h4
      generalize q.2 = c
      generalize q'.2 = d
      revert c d
      decide
  · obtain rfl : k = q.2 := add_right_cancel
      (eq_of_faceWeight_eq_zero hk (by simp [sideWeight_add_two]))
    obtain rfl : l = q'.2 := add_right_cancel
      (eq_of_faceWeight_eq_zero hl (by simp [sideWeight_add_two]))
    exact .inr ⟨hne, hs⟩

/-- On the subspace of `J` the values on a side outside `J` are zero. -/
theorem sideValues_scaleOutside_eq_zero
    {J : Finset (InnerVertex T.side m)} (x : InnerVertex T.side m → ℝ) {q : F × Fin 3}
    (hq : ∃ q', T.IsMate q q') (hJ : ∀ (a : ℕ) (ha : 0 < a) (ham : a < m),
      innerSideVertex T q hq ha ham ∉ J) {a : ℕ} (ha : 0 < a) (ham : a < m) :
    sideValues T (scaleOutside J x 0) q a = 0 := by
  rw [sideValues, dif_pos ⟨ha, ham, hq⟩, scaleOutside, if_neg (hJ a ha ham), zero_mul]

variable [CompactSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] [Fintype F]

variable {q : MvPolynomial (InnerVertex T.side m) ℚ}
  {ks : List (InnerVertex T.side m)} {π : Equiv.Perm (InnerVertex T.side m)}

omit [ChartedSpace (EuclideanHalfSpace 2) M] in
/-- Systems with their images and their flags at the centres, for all positive coordinates
outside the zeros of `q`. -/
theorem exists_images (hm : 0 < m)
    (himage : ∀ (K : Type) [Field K] [CharZero K] (x : InnerVertex T.side m → K),
      (∀ v, x v ≠ 0) → aeval x q ≠ 0 → ImageAt T T
        (fun _ _ (L L' : FramedLocalSystem _ m P) => ∃ L₁ L₂, IsRotationImage T L L₁ ∧
          IsWeylImage (fun _ => Fin.revPerm) L₁ L₂ ∧ IsDualSystem L₂ L') K x
        fun v => xMutationRun (mTriangulationExchange T m) ks x (π v))
    (y : InnerVertex T.side m → ℝ) :
    ∃ (L L₁ L₂ L' : FramedLocalSystem ℝ m P) (G G₂ : F → Fin 3 → Flag ℝ m),
      (∀ f i, IsCornerFlag T L f i triangleCentre (G f i)) ∧
      (∀ f i, IsCornerFlag T L₂ f i triangleCentre (G₂ f i)) ∧
      ((∀ v, 0 < y v) → aeval y q ≠ 0 → HasInnerCoordinates T L y ∧ IsRotationImage T L L₁ ∧
        IsWeylImage (fun _ => Fin.revPerm) L₁ L₂ ∧ IsDualSystem L₂ L' ∧
        HasInnerCoordinates T L'
          fun v => xMutationRun (mTriangulationExchange T m) ks y (π v)) := by
  obtain ⟨L₀, -⟩ := exists_hasInnerCoordinates (T := T) (K := ℝ) hm
    (x := fun _ => 1) fun _ => one_ne_zero
  by_cases h : (∀ v, 0 < y v) ∧ aeval y q ≠ 0
  · obtain ⟨L, hL⟩ := exists_hasInnerCoordinates (T := T) hm fun v => (h.1 v).ne'
    obtain ⟨⟨L', L₁, L₂, h₁, h₂, h₃⟩, hall⟩ := himage ℝ y (fun v => (h.1 v).ne') h.2 L hL
    obtain ⟨G, hG⟩ := exists_centreFlags T L
    obtain ⟨G₂, hG₂⟩ := exists_centreFlags T L₂
    exact ⟨L, L₁, L₂, L', G, G₂, hG, hG₂,
      fun _ _ => ⟨hL, h₁, h₂, h₃, hall L' ⟨L₁, L₂, h₁, h₂, h₃⟩⟩⟩
  · obtain ⟨G, hG⟩ := exists_centreFlags T L₀
    exact ⟨L₀, L₀, L₀, L₀, G, G, hG, hG, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩

omit [CompactSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] [Fintype F] in
/-- The values inside a face are those of the subspace. -/
theorem tendsto_faceValues {J : Finset (InnerVertex T.side m)} {x : InnerVertex T.side m → ℝ}
    {f : F} (hJ : ∀ w, innerFaceVertex T f w ∈ J) (w : TripleIndex m) :
    Tendsto (fun y => faceValues T y f w) (specialisationFilter q J x)
      (𝓝 (faceValues T x f w)) := by
  have h := (tendsto_pi_nhds.1 (tendsto_id.mono_left
    (nhdsWithin_le_nhds (s := {y | (∀ i, 0 < y i) ∧ aeval y q ≠ 0})
      (a := scaleOutside J x 0)))) (innerFaceVertex T f w)
  simp only [scaleOutside, if_pos (hJ w)] at h
  exact h

/-- **The limit inside a triangle.** -/
theorem tendsto_run_faceVertex (hm : 0 < m)
    (himage : ∀ (K : Type) [Field K] [CharZero K] (x : InnerVertex T.side m → K),
      (∀ v, x v ≠ 0) → aeval x q ≠ 0 → ImageAt T T
        (fun _ _ (L L' : FramedLocalSystem _ m P) => ∃ L₁ L₂, IsRotationImage T L L₁ ∧
          IsWeylImage (fun _ => Fin.revPerm) L₁ L₂ ∧ IsDualSystem L₂ L') K x
        fun v => xMutationRun (mTriangulationExchange T m) ks x (π v))
    {J : Finset (InnerVertex T.side m)} {x : InnerVertex T.side m → ℝ} {f : F}
    (hJ : ∀ w, innerFaceVertex T f w ∈ J)
    (hout : ∀ k hq a (ha : 0 < a) (ham : a < m), innerSideVertex T (f, k) hq ha ham ∉ J)
    {S₀ Ψ₀ : Fin 3 → Flag ℝ m} (hS₀ : IsGenericTriple S₀)
    (hv₀ : ∀ w : TripleIndex m, vertexCoordinate S₀ w.1 = faceValues T x f w)
    (hΨ₀ : ∀ k, IsDualFlag (S₀ (k + 1)) (Ψ₀ k)) (w : TripleIndex m)
    (h0 : vertexCoordinate Ψ₀ w.1 ≠ 0) :
    Tendsto (fun y => xMutationRun (mTriangulationExchange T m) ks y (π (innerFaceVertex T f w)))
      (specialisationFilter q J x) (𝓝 (vertexCoordinate Ψ₀ w.1)) := by
  choose L L₁ L₂ L' G G₂ hG hG₂ hgood using exists_images hm himage
  have hev : ∀ᶠ y in specialisationFilter q J x, (∀ v, 0 < y v) ∧ aeval y q ≠ 0 :=
    eventually_mem_nhdsWithin
  have hcoord : ∀ᶠ y in specialisationFilter q J x,
      IsGenericTriple (G y f) ∧ ∀ w, faceValues T y f w = vertexCoordinate (G y f) w.1 :=
    hev.mono fun y hy => ((hasInnerCoordinates_iff hm (fun v => (hy.1 v).ne') (hG y)).1
      (hgood y hy.1 hy.2).1).1 f
  choose Ψ hΨ using fun y i => (existsUnique_isDualFlag (G₂ y f i)).exists
  refine (tendsto_vertexCoordinate_cornerImage hm (hcoord.mono fun y h => h.1) hS₀
    (fun w => ?_) (Φ := fun y => G₂ y f) (fun k => ?_)
    (Eventually.of_forall fun y => hΨ y) hΨ₀ h0).congr' ?_
  · rw [hv₀]
    exact (tendsto_faceValues hJ w).congr' (hcoord.mono fun y h => h.2 w)
  · exact tendstoRep_cornerImage hm (hev.mono fun y h => h.1)
      (tendsto_id.mono_left nhdsWithin_le_nhds)
      (hev.mono fun y h => ⟨(hgood y h.1 h.2).1, (hgood y h.1 h.2).2.1, (hgood y h.1 h.2).2.2.1⟩)
      hG hG₂ f k fun hq a ha ham => sideValues_scaleOutside_eq_zero x hq (hout k hq) ha ham
  · filter_upwards [hev] with y hy
    obtain ⟨-, -, -, h₃, hL'⟩ := hgood y hy.1 hy.2
    exact (((hasInnerCoordinates_dual_iff h₃ (hG₂ y)).1 hL').1 f (Ψ y) (hΨ y)).2 w |>.symm

/-- **The limit on an edge.** -/
theorem tendsto_run_sideVertex (hm : 0 < m) (hinj : ∀ f, Function.Injective (T.side f))
    (himage : ∀ (K : Type) [Field K] [CharZero K] (x : InnerVertex T.side m → K),
      (∀ v, x v ≠ 0) → aeval x q ≠ 0 → ImageAt T T
        (fun _ _ (L L' : FramedLocalSystem _ m P) => ∃ L₁ L₂, IsRotationImage T L L₁ ∧
          IsWeylImage (fun _ => Fin.revPerm) L₁ L₂ ∧ IsDualSystem L₂ L') K x
        fun v => xMutationRun (mTriangulationExchange T m) ks x (π v))
    {J : Finset (InnerVertex T.side m)} {x : InnerVertex T.side m → ℝ} {f g : F} {k k' : Fin 3}
    (hx : ∀ v, 0 < x v) (hmate : T.IsMate (f, k) (g, k'))
    (hJf : ∀ w, innerFaceVertex T f w ∈ J) (hJg : ∀ w, innerFaceVertex T g w ∈ J)
    (hJs : ∀ a (ha : 0 < a) (ham : a < m), innerSideVertex T (f, k) ⟨_, hmate⟩ ha ham ∈ J)
    (hout : ∀ p hq a (ha : 0 < a) (ham : a < m), p ≠ (f, k) → p ≠ (g, k') →
      innerSideVertex T p hq ha ham ∉ J)
    {S₀ S₀' : Fin 3 → Flag ℝ m} (hS₀ : IsGenericTriple S₀) (hS₀' : IsGenericTriple S₀')
    (hv₀ : ∀ w : TripleIndex m, vertexCoordinate S₀ w.1 = faceValues T x f (rotateIndex k w))
    (hv₀' : ∀ w : TripleIndex m, vertexCoordinate S₀' w.1 = faceValues T x g (rotateIndex k' w))
    {Ψ₀ : Fin 4 → Flag ℝ m}
    (hΨ₀ : ∀ i, IsDualFlag (![S₀ 0,
      (crossingElement S₀ S₀' (sideValues T x (f, k)))⁻¹ • S₀' 2, S₀ 1, S₀ 2] (i + 1)) (Ψ₀ i))
    {a : ℕ} (ha : 0 < a) (ham : a < m) (h0 : edgeCoordinate Ψ₀ a ≠ 0) :
    Tendsto (fun y => xMutationRun (mTriangulationExchange T m) ks y
        (π (innerSideVertex T (f, k) ⟨_, hmate⟩ ha ham)))
      (specialisationFilter q J x) (𝓝 (edgeCoordinate Ψ₀ a)) := by
  have hfg : f ≠ g := by
    rintro rfl
    exact hmate.1 (Prod.ext rfl (hinj f hmate.2))
  choose L L₁ L₂ L' G G₂ hG hG₂ hgood using exists_images hm himage
  set l := specialisationFilter q J x
  have hev : ∀ᶠ y in l, (∀ v, 0 < y v) ∧ aeval y q ≠ 0 := eventually_mem_nhdsWithin
  have hto : Tendsto id l (𝓝 (scaleOutside J x 0)) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hcoord : ∀ᶠ y in l,
      (∀ f, IsGenericTriple (G y f) ∧ ∀ w, faceValues T y f w = vertexCoordinate (G y f) w.1) ∧
        centreCrossing T (L y) (f, k) (g, k') =
          crossingElement (sideTriple (G y) (f, k)) (sideTriple (G y) (g, k'))
            (sideValues T y (f, k)) :=
    hev.mono fun y hy =>
      let h := (hasInnerCoordinates_iff hm (fun v => (hy.1 v).ne') (hG y)).1
        (hgood y hy.1 hy.2).1
      ⟨h.1, h.2 _ _ hmate⟩
  have hls : ∀ᶠ y in l, (L₂ y).localSystem = (L y).localSystem :=
    hev.mono fun y hy => (hgood y hy.1 hy.2).2.2.1.1.trans (hgood y hy.1 hy.2).2.1.1
  choose Ψ hΨ using fun y i =>
    (existsUnique_isDualFlag (sideQuad (T := T) (L₂ y) (G₂ y) (f, k) (g, k') i)).exists
  have hface : ∀ (h : F) (j : Fin 3), (∀ w, innerFaceVertex T h w ∈ J) →
      ∀ (S : Fin 3 → Flag ℝ m),
        (∀ w : TripleIndex m, vertexCoordinate S w.1 = faceValues T x h (rotateIndex j w)) →
      ∀ w : TripleIndex m, Tendsto (fun y => vertexCoordinate (sideTriple (G y) (h, j)) w.1) l
        (𝓝 (vertexCoordinate S w.1)) := fun h j hJ S hS w => by
    simp only [vertexCoordinate_sideTriple, hS]
    exact (tendsto_faceValues hJ _).congr' (hcoord.mono fun y hy => (hy.1 h).2 _)
  have hcorner : ∀ (h : F) (j : Fin 3), ((h, j) ≠ (f, k) ∧ (h, j) ≠ (g, k')) →
      TendstoRep QuotientGroup.mk l
        (fun y => projFrame (sideTriple (G y) (h, j)) • G₂ y h j)
        ((revFrame : GL (Fin m) ℝ) : Flag ℝ m) := fun h j hne =>
    tendstoRep_cornerImage hm (hev.mono fun y h => h.1) hto
      (hev.mono fun y h => ⟨(hgood y h.1 h.2).1, (hgood y h.1 h.2).2.1, (hgood y h.1 h.2).2.2.1⟩)
      hG hG₂ h j fun hq b hb hbm => sideValues_scaleOutside_eq_zero x hq
        (fun c hc hcm => hout _ hq c hc hcm hne.1 hne.2) hb hbm
  have hrot : ∀ (h : F) (j i : Fin 3) (y : InnerVertex T.side m → ℝ),
      (fun c => sideTriple (G y) (h, j) (i + c)) = sideTriple (G y) (h, j + i) :=
    fun h j i y => funext fun c => congrArg (G y h) (add_assoc j i c).symm
  refine (tendsto_edgeCoordinate_cornerImage hm
    (S := fun y => sideTriple (G y) (f, k)) (S' := fun y => sideTriple (G y) (g, k'))
    (hcoord.mono fun y h => (h.1 f).1.rotate k) hS₀ (hface f k hJf S₀ hv₀)
    (hcoord.mono fun y h => (h.1 g).1.rotate k') hS₀' (hface g k' hJg S₀' hv₀')
    (ξ := fun y => sideValues T y (f, k)) (ξ₀ := sideValues T x (f, k)) (fun b hb hbm => ?_)
    (fun b _ _ => sideValues_ne_zero (fun v => (hx v).ne') _ b)
    (Φ := fun y => sideTriple (G₂ y) (f, k)) (Φ' := fun y => sideTriple (G₂ y) (g, k'))
    (Ψ := Ψ) ?_ (fun i hi => ?_) (fun i hi => ?_) ?_ hΨ₀ h0).congr' ?_
  · have e : ∀ z : InnerVertex T.side m → ℝ, sideValues T z (f, k) b =
        z (innerSideVertex T (f, k) ⟨_, hmate⟩ hb hbm) := fun z => by
      rw [sideValues, dif_pos ⟨hb, hbm, (g, k'), hmate⟩]
    simp only [e]
    simpa only [scaleOutside, if_pos (hJs b hb hbm), id_eq] using
      tendsto_pi_nhds.1 hto (innerSideVertex T (f, k) ⟨_, hmate⟩ hb hbm)
  · filter_upwards [hcoord, hls] with y hy hy'
    rw [← hy.2, ← centreCrossing_of_localSystem_eq hy']
    exact (centreCrossing_smul_ends (hG₂ y) hmate).1
  · simp only [hrot]
    exact hcorner f (k + i) ⟨fun e => hi (by simpa using congrArg Prod.snd e),
      fun e => hfg (congrArg Prod.fst e)⟩
  · simp only [hrot]
    exact hcorner g (k' + i) ⟨fun e => hfg (congrArg Prod.fst e).symm,
      fun e => hi (by simpa using congrArg Prod.snd e)⟩
  · filter_upwards [hcoord, hls] with y hy hy' i
    rw [← hy.2, ← centreCrossing_of_localSystem_eq hy']
    exact hΨ y i
  · filter_upwards [hev] with y hy
    obtain ⟨-, -, -, h₃, hL'⟩ := hgood y hy.1 hy.2
    have e := ((hasInnerCoordinates_dual_iff h₃ (hG₂ y)).1 hL').2 _ _ hmate (Ψ y) (hΨ y) a ha ham
    rw [sideValues, dif_pos ⟨ha, ham, _, hmate⟩] at e
    exact e.symm

end GarsideBaxter.DonaldsonThomas
