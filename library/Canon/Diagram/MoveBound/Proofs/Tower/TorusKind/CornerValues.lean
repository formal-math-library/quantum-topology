/-
The corner values of a flat surface parallel to the boundary.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.PeripheralSide
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.Truncation
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.SheetColour
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutSurface

/-!
# Corner values from a parallel torus

A flat surface with a choice of sides has a collar.  When it goes to a torus parallel to a
boundary torus, the product lies on one side of the collar exactly, so at every point of an edge
one of the two neighbours is in the product, and the colour of the product side over one lift has
the values at the corners that a returning band needs.

* `LowDimensionalTopology.Tower.mem_side_iff_not_mem`: one neighbour is in the product.
* `LowDimensionalTopology.Tower.exists_cornerValues`: **the corner values**.
* `LowDimensionalTopology.Tower.exists_cornerValues_coned`: the same on a coned gluing below a cut.
-/

open Set Topology Equiv NormalSurface TetrahedralGluing FlagSurface NormalSurfaces
open NormalSurfaces.Haken NormalSurfaces.TorusUniqueness

noncomputable section

namespace LowDimensionalTopology.Tower

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {x : τ × Fin 10 → ℕ} {V : Set g.space} {T : PathTransport V G}
  {place : (Σ _ : τ, stdSimplex ℝ (Fin 4)) → G}

/-- Near a disc every corner level is a half or more. -/
theorem half_le_cornerLevel_of_near (hx : IsFlatCoordinates g x) {t : τ} {k : Fin 7} {j : ℕ}
    (hj : j < x (t, k.castLE (by norm_num))) {y : stdSimplex ℝ (Fin 4)}
    (hy : |discLevel x t k y - (j + 1)| ≤ 1 / 2) (a : Fin 4) :
    1 / 2 ≤ cornerLevel x t a y := by
  by_contra ha
  rw [not_le] at ha
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hT : (0 : ℝ) ≤ triangles x t a := Nat.cast_nonneg _
  by_cases hk : k.val < 4
  · simp only [discLevel, dif_pos hk] at h1 h2
    rcases eq_or_ne (⟨k.val, hk⟩ : Fin 4) a with rfl | hne
    · linarith
    · have hjT : (j : ℝ) + 1 ≤ triangles x t ⟨k.val, hk⟩ := by
        exact_mod_cast Nat.succ_le_of_lt hj
      linarith [hx.cornerLevel_add_cornerLevel_ge (t := t) hne y]
  · simp only [discLevel, dif_neg hk] at h1 h2
    have hjQ : (j : ℝ) + 1 ≤ squares x t ⟨k.val - 4, by omega⟩ := by
      have : x (t, k.castLE (by norm_num)) = squares x t ⟨k.val - 4, by omega⟩ :=
        congrArg x (Prod.ext rfl (Fin.ext (show k.val = k.val - 4 + 4 by omega)))
      exact_mod_cast this ▸ Nat.succ_le_of_lt hj
    by_cases hn : IsNearSide ⟨k.val - 4, by omega⟩ a
    · linarith [hx.squareLevel_le (t := t) hn y]
    · linarith [hx.le_squareLevel (t := t) hn y]

variable {X : Type} [TopologicalSpace X] [T2Space X]
  (hX : Canon.IsTopologicalManifoldWithBoundary 3 X)
  (e : V ≃ₜ Canon.manifoldInterior 3 X) {B W : Set X}

include hX in
/-- **At a point of an edge one of the two neighbours is in the product.** -/
theorem mem_side_iff_not_mem [Finite τ] (hx : IsFlatCoordinates g x)
    {ν : τ × Fin 10 × ℕ → ZMod 2} (hν : IsSideChoice g x ν)
    (hV : ∀ t (y : stdSimplex ℝ (Fin 4)), (∀ a, 1 / 2 ≤ cornerLevel x t a y) → toSpace g t y ∈ V)
    (hpar : IsParallelBy (Subtype.val '' (e '' (Subtype.val ⁻¹' flatSurface x g : Set V))) B W)
    (hB : Disjoint B (Canon.manifoldInterior 3 X)) (o : OrientedEdge τ) (i : ℕ)
    (hi : i < edgeCount x o) (p q : V)
    (hp : (p : g.space) = toSpace g o.1.1 (edgeLevel x o.1.1 o.1.2.1 o.1.2.2 (i + 1 / 2)))
    (hq : (q : g.space) = toSpace g o.1.1 (edgeLevel x o.1.1 o.1.2.1 o.1.2.2 (i + 3 / 2))) :
    p ∈ e ⁻¹' (Subtype.val ⁻¹' W) ↔ q ∉ e ⁻¹' (Subtype.val ⁻¹' W) := by
  classical
  have hside := exists_isProductSide_of_isParallelBy hX e hpar hB
  obtain ⟨Φ, hΦ, rfl, h0, h1⟩ := hpar
  have hsV := flatSurface_subset hx hV
  -- the torus parametrises the surface
  let F : V → X := fun v => (e v : X)
  have hF : IsOpenEmbedding F := by
    refine (((Canon.isOpen_manifoldInterior (n := 3) (M := X)).isOpenEmbedding_subtypeVal).comp
      e.isOpenEmbedding)
  let ι : (Subtype.val ⁻¹' flatSurface x g : Set V) ≃ₜ flatSurface x g :=
    { toFun := fun y => ⟨y.1.1, y.2⟩
      invFun := fun y => ⟨⟨y.1, hsV y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let θ : Circle × Circle ≃ₜ flatSurface x g :=
    (((hΦ.comp (isEmbedding_prodMkLeft (0 : unitInterval))).toHomeomorph.trans
      (Homeomorph.setCongr (h0.trans (image_image Subtype.val e _)))).trans
        (hF.isEmbedding.homeomorphImage _).symm).trans ι
  obtain ⟨hc, hr, hc0⟩ := hx.isOpenEmbedding_flatCollar hν (η := 1 / 3) (by norm_num) (by norm_num)
  have hmem : ∀ z : flatSurface x g × ℝ, flatCollar g x ν (1 / 3) z ∈ V := fun z => by
    obtain ⟨t, y, ⟨k, j, hj, hy⟩, hty⟩ := mem_iUnion.1 (hr.subset (mem_range_self z))
    rw [← hty]
    exact hV t y (half_le_cornerLevel_of_near hx hj
      ((show |_| < (1 / 3 : ℝ) from hy).le.trans (by norm_num)))
  let c : flatSurface x g × ℝ → V := fun z => ⟨flatCollar g x ν (1 / 3) z, hmem z⟩
  have hco : IsOpenEmbedding c := by
    refine ⟨IsEmbedding.of_comp (hc.continuous.subtype_mk _) continuous_subtype_val hc.isEmbedding,
      ?_⟩
    rw [show range c = Subtype.val ⁻¹' range (flatCollar g x ν (1 / 3)) from
      Set.ext fun v => ⟨fun ⟨z, h⟩ => ⟨z, congrArg Subtype.val h⟩,
        fun ⟨z, h⟩ => ⟨z, Subtype.ext h⟩⟩]
    exact hc.isOpen_range.preimage continuous_subtype_val
  let d : (Circle × Circle) × ℝ → X := fun z => F (c (θ z.1, z.2))
  have hd : IsOpenEmbedding d :=
    hF.comp (hco.comp (θ.isOpenEmbedding.prodMap IsOpenEmbedding.id))
  have hd0 : ∀ k, d (k, 0) = Φ (k, 0) := fun k => by
    have hθ : F ⟨(θ k).1, hsV (θ k).2⟩ = Φ (k, 0) := by
      have h := congrArg Subtype.val ((hF.isEmbedding.homeomorphImage
        (Subtype.val ⁻¹' flatSurface x g : Set V)).apply_symm_apply
        (Homeomorph.setCongr (h0.trans (image_image Subtype.val e _))
          ((hΦ.comp (isEmbedding_prodMkLeft (0 : unitInterval))).toHomeomorph k)))
      exact h
    rw [← hθ]
    exact congrArg F (Subtype.ext (hc0 (θ k)))
  obtain ⟨s, hs, hsd⟩ := TorusFamily.exists_side hΦ hX hd hd0 fun k ⟨z, hz⟩ =>
    disjoint_left.1 hB (h1.subset (mem_range_self k))
      (show Φ (k, 1) ∈ Canon.manifoldInterior 3 X from hz ▸ (e (c (θ z.1, z.2))).2)
  -- the two points a quarter beside the point
  obtain ⟨⟨t, a, b⟩, hab⟩ := o
  simp only at hp hq ⊢
  obtain ⟨f, hfa, hfb⟩ : ∃ f : Fin 4, f ≠ a ∧ f ≠ b :=
    (by decide : ∀ a b : Fin 4, ∃ f, f ≠ a ∧ f ≠ b) a b
  obtain ⟨k, j, ε, hj, -, hlev⟩ := discLevel_flagAt hx ⟨(t, a, b), hab⟩ f hfa hfb i hi
  have hg : (edgeGaps x t a b : ℝ) = edgeCount x ⟨(t, a, b), hab⟩ + 1 := by
    exact_mod_cast edgeGaps_eq_succ ⟨(t, a, b), hab⟩
  have hin : (i : ℝ) + 1 ≤ edgeCount x ⟨(t, a, b), hab⟩ := by exact_mod_cast Nat.succ_le_of_lt hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  set σ := signedBy (ν (t, k.castLE (by norm_num), j)) (signedBy ε 1) with hσ
  have hσ1 : σ = 1 ∨ σ = -1 := by
    rw [hσ]
    unfold signedBy
    split_ifs <;> norm_num
  have key : ∀ (r : ℝ) (v : V), (v : g.space) = toSpace g t (edgeLevel x t a b r) →
      |r - (i + 1)| = 1 / 4 → (v ∈ e ⁻¹' (Subtype.val ⁻¹' range Φ) ↔
        0 < s * (σ * (r - (i + 1)))) := by
    intro r v hv hr'
    obtain ⟨hr1, hr2⟩ := abs_le.1 hr'.le
    have hl := hlev r ⟨by linarith, by linarith⟩
    have hnear : |discLevel x t k (edgeLevel x t a b r) - (j + 1)| < 1 / 3 := by
      rw [hl, abs_signedBy, hr']
      norm_num
    have hvs : (v : g.space) ∈ flatSlab g x {r | |r| < 1 / 3} :=
      mem_iUnion.2 ⟨t, edgeLevel x t a b r, ⟨k, j, hj, hnear⟩, hv.symm⟩
    obtain ⟨⟨w, h⟩, hwh⟩ := hr.superset hvs
    have hoff : flatOffset g x ν v = collarHeight (1 / 3) h := by
      rw [← hwh]
      have hwS : (w : g.space) ∈ flatSlab g x {r | |r| ≤ 1 / 3} := by
        have hw0 : (w : g.space) ∈ flatSlab g x {0} := hx.flatSlab_singleton.symm ▸ w.2
        have hsub : flatSlab g x {0} ⊆ flatSlab g x {r | |r| ≤ 1 / 3} :=
          iUnion_mono fun t => image_mono fun y ⟨k, j, hj, hy⟩ => ⟨k, j, hj, by
            show |discLevel x t k y - (j + 1)| ≤ 1 / 3
            rw [show discLevel x t k y - (j + 1) = 0 from hy]
            norm_num⟩
        exact hsub hw0
      exact ((hx.flatShift_spec hν (η := 1 / 3) (by norm_num) hwS).2.2 _
        ((abs_collarHeight_lt (by norm_num) h).trans (by norm_num))).1
    rw [hv, hx.flatOffset_toSpace hν hj (hnear.trans (by norm_num)), hl,
      Retriangulate.collarHeight_eq] at hoff
    have hσr : σ * (r - (i + 1)) = 1 / 3 * (h / (1 + |h|)) := by
      rw [← hoff, hσ]
      unfold signedBy
      split_ifs <;> ring
    have hpos : (0 : ℝ) < 1 + |h| := by positivity
    have hdv : d (θ.symm w, h) = F v := congrArg F (Subtype.ext (by
      show flatCollar g x ν (1 / 3) (θ (θ.symm w), h) = v
      rw [θ.apply_symm_apply]
      exact hwh))
    show F v ∈ range Φ ↔ _
    rw [← hdv, hsd, hσr]
    have hne : h ≠ 0 := by
      rintro rfl
      simp only [zero_div, mul_zero, mul_eq_zero] at hσr
      rcases hσr with h' | h'
      · rcases hσ1 with h'' | h'' <;> rw [h''] at h' <;> norm_num at h'
      · rw [h'] at hr'
        norm_num at hr'
    rw [show s * (1 / 3 * (h / (1 + |h|))) = s * h / (3 * (1 + |h|)) by field_simp,
      lt_div_iff₀ (by positivity), zero_mul]
    exact ⟨fun h' => h'.lt_of_ne (by rcases hs with rfl | rfl <;> simpa [eq_comm] using hne),
      le_of_lt⟩
  -- along the edge up to the middles
  have hmove : ∀ (r r' : ℝ) (v v' : V), (v : g.space) = toSpace g t (edgeLevel x t a b r) →
      (v' : g.space) = toSpace g t (edgeLevel x t a b r') →
      (∀ m ∈ uIcc r r', 1 / 2 ≤ m ∧ m ≤ edgeGaps x t a b - 1 / 2 ∧ ∀ n : ℕ, m ≠ n + 1) →
      (v ∈ e ⁻¹' (Subtype.val ⁻¹' range Φ) ↔ v' ∈ e ⁻¹' (Subtype.val ⁻¹' range Φ)) := by
    intro r r' v v' hv hv' hm
    obtain ⟨hr1, hr2, -⟩ := hm r left_mem_uIcc
    obtain ⟨hr1', hr2', -⟩ := hm r' right_mem_uIcc
    have hseg : ∀ u : unitInterval, r + (u : ℝ) * (r' - r) ∈ uIcc r r' := fun u => by
      rw [← segment_eq_uIcc, segment_eq_image']
      exact ⟨u, u.2, rfl⟩
    let f : Path v v' :=
      { toFun := fun u => ⟨toSpace g t (edgeLevel x t a b (r + u * (r' - r))), hV t _
          (half_le_cornerLevel_edgeLevel hab (hm _ (hseg u)).1 (hm _ (hseg u)).2.1)⟩
        continuous_toFun := Continuous.subtype_mk (continuous_quot_mk.comp ((continuous_sigmaMk :
          Continuous (Sigma.mk (β := fun _ : τ => stdSimplex ℝ (Fin 4)) t)).comp
            (Continuous.subtype_mk (f := fun u : unitInterval =>
              (1 - (projIcc 0 1 zero_le_one ((r + (u : ℝ) * (r' - r)) / edgeGaps x t a b) : ℝ)) •
                (Pi.single a 1 : Fin 4 → ℝ) +
              (projIcc 0 1 zero_le_one ((r + (u : ℝ) * (r' - r)) / edgeGaps x t a b) : ℝ) •
                Pi.single b 1) (by fun_prop) _))) _
        source' := Subtype.ext (by simpa using hv.symm)
        target' := Subtype.ext (by simpa using hv'.symm) }
    have hoff : ∀ u, f u ∉ (Subtype.val ⁻¹' flatSurface x g : Set V) := fun u hS => by
      obtain ⟨h1m, h2m, h3m⟩ := hm _ (hseg u)
      obtain ⟨n, -, hn⟩ := edgeLevel_mem_surface hx ⟨(t, a, b), hab⟩
        ⟨by linarith, by linarith⟩ hS
      exact h3m n hn
    exact ⟨fun h => by simpa using hside.path_mem h f hoff 1, fun h => by
      simpa using hside.path_mem h f.symm (fun u => hoff _) 1⟩
  have hquarter : ∀ r : ℝ, |r - (i + 1)| = 1 / 4 →
      toSpace g t (edgeLevel x t a b r) ∈ V := fun r hr => by
    obtain ⟨h1', h2'⟩ := abs_le.1 hr.le
    exact hV t _ (half_le_cornerLevel_edgeLevel hab (by linarith) (by linarith))
  have hl : |(i : ℝ) + 3 / 4 - (i + 1)| = 1 / 4 := by norm_num
  have hu : |(i : ℝ) + 5 / 4 - (i + 1)| = 1 / 4 := by norm_num
  have hno : ∀ m : ℝ, (i : ℝ) + 1 / 2 ≤ m → m ≤ i + 3 / 2 → m ≠ i + 1 → ∀ n : ℕ, m ≠ n + 1 := by
    intro m h1' h2' h3' n hn
    rcases lt_trichotomy n i with hlt | rfl | hgt
    · have : (n : ℝ) + 1 ≤ i := by exact_mod_cast hlt
      linarith
    · exact h3' hn
    · have : (i : ℝ) + 1 ≤ n := by exact_mod_cast hgt
      linarith
  rw [hmove (i + 1 / 2) (i + 3 / 4) p ⟨_, hquarter _ hl⟩ hp rfl (fun m hm => by
      rw [uIcc_of_le (by linarith), mem_Icc] at hm
      exact ⟨by linarith, by linarith, hno m hm.1 (by linarith) (by linarith)⟩),
    hmove (i + 3 / 2) (i + 5 / 4) q ⟨_, hquarter _ hu⟩ hq rfl (fun m hm => by
      rw [uIcc_of_ge (by linarith), mem_Icc] at hm
      exact ⟨by linarith, by linarith, hno m (by linarith) hm.2 (by linarith)⟩),
    key _ _ rfl hl, key _ _ rfl hu]
  rcases hs with rfl | rfl <;> rcases hσ1 with h | h <;> rw [h] <;> norm_num

open scoped Classical in
include hX in
/-- **The corner values of a flat surface parallel to the boundary.** -/
theorem exists_cornerValues [Finite τ] (hx : IsFlatCoordinates g x)
    {ν : τ × Fin 10 × ℕ → ZMod 2} (hν : IsSideChoice g x ν)
    (hV : ∀ t (y : stdSimplex ℝ (Fin 4)), (∀ a, 1 / 2 ≤ cornerLevel x t a y) → toSpace g t y ∈ V)
    (hpar : IsParallelBy (Subtype.val '' (e '' (Subtype.val ⁻¹' flatSurface x g : Set V))) B W)
    (hB : Disjoint B (Canon.manifoldInterior 3 X)) (hT : FollowsInTetrahedra V T place)
    (hκ' : DiffersByTranslations V place κ) (hκ : ∀ f, κ f * κ (g.partner f) = 1)
    (ψ₀ : CellFlag (liftCoordinates G x)) :
    ∃ u : τ × G → Fin 4 → ZMod 2,
      (∀ f i, i ≠ f.2 →
        u ((liftGluing g κ hκ).partner f).1 ((liftGluing g κ hκ).vertexMap f i) = u f.1 i) ∧
      (∀ (o : OrientedEdge (τ × G)) c hca hcb, u o.1.1 o.1.2.1 + u o.1.1 o.1.2.2 =
        (Nat.count (Carried.componentPlaces hκ hx.matching ψ₀ o c hca hcb)
          (edgeCount (liftCoordinates G x) o) : ZMod 2)) ∧
      (∀ (o : OrientedEdge (τ × G)) c hca hcb i, i < edgeCount (liftCoordinates G x) o →
        ¬ Carried.componentPlaces hκ hx.matching ψ₀ o c hca hcb i → u o.1.1 o.1.2.1 +
          (Nat.count (Carried.componentPlaces hκ hx.matching ψ₀ o c hca hcb) i : ZMod 2) = 0) ∧
      ∀ t, Carried.wallSetoid hx.matching hκ ψ₀ (translate t ψ₀) →
        ∀ T i, u (T.1, t * T.2) i = u T i := by
  have hW := exists_isProductSide_of_isParallelBy hX e hpar hB
  obtain ⟨u, h1, h2, h3, h4⟩ := exists_sideColour hx hV hT hW hκ hκ' ψ₀
    fun o i hi p q hp hq => mem_side_iff_not_mem hX e hx hν hV hpar hB o i hi p q hp hq
  have hcount : ∀ (p q : ℕ → Prop) {_ : DecidablePred p} {_ : DecidablePred q},
      (∀ i, p i ↔ q i) → ∀ n, (Nat.count p n : ZMod 2) = Nat.count q n := fun p q _ _ h n => by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range,
      Finset.filter_congr fun i _ => h i]
  refine ⟨u, h1, fun o c hca hcb => (h2 o c hca hcb).trans
      (hcount _ _ (fun i => Iff.rfl) _), fun o c hca hcb i hi hn => ?_,
    fun t ht T i => h4 t ht T.1 T.2 i⟩
  rw [← h3 o c hca hcb i hi fun h => hn ⟨hi, h⟩]
  exact congrArg _ (hcount _ _ (fun j => Iff.rfl) _).symm

variable {K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))} (hK : K.faces.Finite)
  (hP : Port.IsPLManifoldSet 3 K.space) [PathConnectedSpace K.space] (x₀ : K.space)

open scoped Classical in
/-- **The corner values on a coned gluing**: below a cut above all middles of gaps the image of the
surface is parallel to a boundary torus. -/
theorem exists_cornerValues_coned
    (hman : Canon.IsTopologicalManifoldWithBoundary 3 K.space)
    {z : Fin (conedTets hK).card × Fin 10 → ℕ} (hz : IsFlatCoordinates (conedGluing hK hP) z)
    {ν : Fin (conedTets hK).card × Fin 10 × ℕ → ZMod 2}
    (hν : IsSideChoice (conedGluing hK hP) z ν) {b : ℝ} (hb : b < 1)
    (hcore : ∀ t (y : stdSimplex ℝ (Fin 4)), (∀ a, 1 / 2 ≤ cornerLevel z t a y) →
      apexWeight hK hP (Quot.mk _ ⟨t, y⟩) < b)
    (e : {q // apexWeight hK hP q ≤ b} ≃ₜ K.space)
    (hfr : ∀ q, (e q : EuclideanSpace ℝ (Fin 3)) ∈ frontier K.space ↔ apexWeight hK hP q = b)
    {a : K.space} {W : Set K.space}
    (hpar : IsParallelBy (e '' (Subtype.val ⁻¹' flatSurface z (conedGluing hK hP)))
      (connectedComponentIn (Canon.manifoldBoundary 3 K.space) a) W)
    (hκ : ∀ f, conedTranslation hK hP x₀ f *
      conedTranslation hK hP x₀ ((conedGluing hK hP).partner f) = 1)
    (ψ₀ : CellFlag (liftCoordinates (FundamentalGroup K.space x₀) z)) :
    ∃ u : Fin (conedTets hK).card × FundamentalGroup K.space x₀ → Fin 4 → ZMod 2,
      (∀ f i, i ≠ f.2 → u ((liftGluing (conedGluing hK hP) _ hκ).partner f).1
        ((liftGluing (conedGluing hK hP) _ hκ).vertexMap f i) = u f.1 i) ∧
      (∀ o c hca hcb, u o.1.1 o.1.2.1 + u o.1.1 o.1.2.2 =
        (Nat.count (Carried.componentPlaces hκ hz.matching ψ₀ o c hca hcb)
          (edgeCount (liftCoordinates _ z) o) : ZMod 2)) ∧
      (∀ o c hca hcb i, i < edgeCount (liftCoordinates _ z) o →
        ¬ Carried.componentPlaces hκ hz.matching ψ₀ o c hca hcb i → u o.1.1 o.1.2.1 +
          (Nat.count (Carried.componentPlaces hκ hz.matching ψ₀ o c hca hcb) i : ZMod 2) = 0) ∧
      ∀ t, Carried.wallSetoid hz.matching hκ ψ₀ (translate t ψ₀) →
        ∀ T i, u (T.1, t * T.2) i = u T i := by
  let V : Set (conedGluing hK hP).space := {q | apexWeight hK hP q < b}
  obtain ⟨e', he'⟩ := exists_interiorHomeomorph e hfr
  let inc : C(V, apexFree hK hP) :=
    ⟨fun q => ⟨q.1, (show apexWeight hK hP q.1 < 1 from lt_trans q.2 hb).ne⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hsV : flatSurface z (conedGluing hK hP) ⊆ V :=
    flatSurface_subset hz fun t y hy => hcore t y hy
  have himg : Subtype.val ''
      (e' '' (Subtype.val ⁻¹' flatSurface z (conedGluing hK hP) : Set V)) =
        e '' (Subtype.val ⁻¹' flatSurface z (conedGluing hK hP)) := by
    rw [image_image]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨⟨q.1, le_of_lt q.2⟩, hq, (he' q).symm⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨⟨q.1, hsV hq⟩, hq, he' ⟨q.1, hsV hq⟩⟩
  refine exists_cornerValues hman e' hz hν (fun t y hy => hcore t y hy) (himg.symm ▸ hpar)
    ((disjoint_compl_left.mono_left (connectedComponentIn_subset _ _)))
    (T := (conedTransport hK hP x₀).comap inc) (place := conedPlace hK hP x₀)
    (fun t q q' δ v v' ρ hρ =>
      followsInTetrahedra_conedPlace hK hP x₀ t δ (ρ.map inc.continuous) hρ)
    (fun f q hq hqV => differsByTranslations_conedPlace hK hP x₀ f q hq
      (show apexWeight hK hP (Quot.mk _ ⟨f.1, q⟩) < 1 from lt_trans hqV hb).ne) hκ ψ₀

end LowDimensionalTopology.Tower

end
