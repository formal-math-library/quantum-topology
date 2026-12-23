/-
The group of the two cores placed with the bore of the band moved dies with two rectangle loops.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.NullLinking
import Canon.Lemmas.FloerApplications.HaydenSundberg.RunEnd
import Canon.Lemmas.FloerApplications.HaydenSundberg.RunTransport
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.BandKillingRuns
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.ComponentCircle

/-!
# The side with the band moved

Off the rim of the band's rectangle the two cores move to either side of a plane across it, so a
homomorphism of their group that kills the loop round it is a product of homomorphisms of the two
groups of the cores alone.  The loop round the rectangle of the handle dies in the group of the
second core and generates that of the first, so the first factor is trivial.  The loop of the band
then generates the group of the second core, so the second factor is trivial too.

## Main results

* `FarFloer.HaydenSundberg.eq_one_of_bandMoved`.
-/

open Set Knot Knot.PolygonChain PolyLink FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The boundaries of the rectangles of the handle and of the band. -/
def pairRims : Set E3 :=
  rectBoundary (-48) 551 (7085/2) (-3/2) (3/2) ∪
    rectBoundary (669/2) 471 (6485/2) (-3/2) (3/2)

namespace BandMoved

/-- The boundary of a rectangle is closed. -/
theorem isClosed_rectBoundary (x₀ x₁ y z₀ z₁ : ℝ) : IsClosed (rectBoundary x₀ x₁ y z₀ z₁) := by
  have h : ∀ k : Fin 3, Continuous fun p : E3 => p k := fun k => PiLp.continuous_apply 2 _ k
  exact (isClosed_eq (h 1) continuous_const).inter ((isClosed_Icc.preimage (h 0)).inter
    ((isClosed_Icc.preimage (h 2)).inter ((isClosed_eq (h 0) continuous_const).union
      ((isClosed_eq (h 0) continuous_const).union ((isClosed_eq (h 2) continuous_const).union
        (isClosed_eq (h 2) continuous_const))))))

/-- A triangle clear of the sides of the handle's rectangle misses its boundary. -/
theorem triangle_subset_handle (A B C : Point) (h : clearOf handleRim A B C) :
    triangle (point (200000 : ℝ)⁻¹ A) (point (200000 : ℝ)⁻¹ B) (point (200000 : ℝ)⁻¹ C) ⊆
      (rectBoundary (-48) 551 (7085/2) (-3/2) (3/2))ᶜ :=
  triangle_subset_compl_rectBoundary (by norm_num) h (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- A triangle clear of the sides of the band's rectangle misses its boundary. -/
theorem triangle_subset_band (A B C : Point) (h : clearOf bandRim A B C) :
    triangle (point (200000 : ℝ)⁻¹ A) (point (200000 : ℝ)⁻¹ B) (point (200000 : ℝ)⁻¹ C) ⊆
      (rectBoundary (669/2) 471 (6485/2) (-3/2) (3/2))ᶜ :=
  triangle_subset_compl_rectBoundary (by norm_num) h (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

set_option maxRecDepth 100000 in
/-- The edges of the cores miss the sides of both rectangles, by the faster test. -/
theorem clear_edges :
    ((allEdges bandMovedCores).all fun e =>
      clearFastB (-9600000) 110200000 708500000 (-300000) 300000 e.1 e.1 e.2 &&
        clearFastB 66900000 94200000 648500000 (-300000) 300000 e.1 e.1 e.2) = true := by
  decide +kernel

/-- The cores miss the rims. -/
theorem carrier_subset : (polyLink 2 (200000 : ℝ)⁻¹ bandMovedCores).carrier ⊆ pairRimsᶜ := by
  rintro x ⟨e, he, hx⟩
  obtain ⟨e₀, he₀, rfl⟩ := exists_of_mem_edges he
  have h := List.all_eq_true.1 clear_edges e₀ he₀
  rw [Bool.and_eq_true] at h
  have ht : x ∈ triangle (point (200000 : ℝ)⁻¹ e₀.1) (point (200000 : ℝ)⁻¹ e₀.1)
      (point (200000 : ℝ)⁻¹ e₀.2) := by
    obtain ⟨α, β, hα, hβ, hs, rfl⟩ := hx
    exact ⟨α, 0, β, hα, le_rfl, hβ, by linarith, by simp⟩
  exact fun hx' => hx'.elim
    (triangle_subset_handle _ _ _ (clearOf_of_clearFastB (by norm_num) (by norm_num) h.1) ht)
    (triangle_subset_band _ _ _ (clearOf_of_clearFastB (by norm_num) (by norm_num) h.2) ht)

/-- **A component that runs to a triangle across a rectangle.**  If one component runs off the
rim of a rectangle to a triangle with one edge across it, the loop round the rectangle normally
generates the group of that component alone. -/
theorem eq_one_of_component_run {L : Link (𝓡 3) E3 2} {x₀ x₁ y z₀ z₁ : ℝ}
    (hL : IsRoundedWithin (rectBoundary x₀ x₁ y z₀ z₁)ᶜ
      (polyLink 2 (200000 : ℝ)⁻¹ bandMovedCores) L)
    (hc : (polyLink 2 (200000 : ℝ)⁻¹ bandMovedCores).carrier ⊆ (rectBoundary x₀ x₁ y z₀ z₁)ᶜ)
    (i : Fin 2) {safe : Point → Point → Point → Bool}
    (hsafe : ∀ A B C, safe A B C → triangle (point (200000 : ℝ)⁻¹ A) (point (200000 : ℝ)⁻¹ B)
      (point (200000 : ℝ)⁻¹ C) ⊆ (rectBoundary x₀ x₁ y z₀ z₁)ᶜ)
    {steps : List Step} {T : List (List Point)}
    (hrun : run steps [bandMovedCores.getD i []] = some T)
    (hst : runSafe safe steps [bandMovedCores.getD i []]) {A B : E3}
    (hAB : (A, B) ∈ edgeList (polyLink 1 (200000 : ℝ)⁻¹ T 0))
    (hy : y ∈ Ioo (A 1) (B 1) ∨ y ∈ Ioo (B 1) (A 1))
    (hcross : ∀ p ∈ segment ℝ A B, p 1 = y → p 0 ∈ Ioo x₀ x₁ ∧ p 2 ∈ Ioo z₀ z₁)
    (hother : ∀ e ∈ edgeList (polyLink 1 (200000 : ℝ)⁻¹ T 0), e ≠ (A, B) →
      ∀ p ∈ segment ℝ e.1 e.2, p 1 = y → ¬(p 0 ∈ Icc x₀ x₁ ∧ p 2 ∈ Icc z₀ z₁))
    (h : rectBoundary x₀ x₁ y z₀ z₁ ⊆ (L.complementOf {i} : Set E3))
    {G : Type*} [Group G] {p : L.complementOf {i}}
    (φ : FundamentalGroup (L.complementOf {i}) p →* G) (hk : KillsLoop φ (rectLoopIn h)) :
    φ = 1 := by
  have hU := (isClosed_rectBoundary x₀ x₁ y z₀ z₁).isOpen_compl
  have hs : (0 : ℝ) < (200000 : ℝ)⁻¹ := by norm_num
  have hP := embedded_bandMovedCores hs
  have heq : (fun _ : Fin 1 => polyLink 2 (200000 : ℝ)⁻¹ bandMovedCores i) =
      polyLink 1 (200000 : ℝ)⁻¹ [bandMovedCores.getD i []] := by
    funext j
    fin_cases j
    rfl
  have hsub : PolyLink.edges (n := 1) (fun _ => polyLink 2 (200000 : ℝ)⁻¹ bandMovedCores i) ⊆
      (polyLink 2 (200000 : ℝ)⁻¹ bandMovedCores).edges := fun e ⟨_, he⟩ => ⟨i, he⟩
  have hP₁ : (polyLink 1 (200000 : ℝ)⁻¹ [bandMovedCores.getD i []]).Embedded := heq ▸
    ⟨fun _ => hP.three_le i, fun _ => hP.nodup i,
      fun j k hjk => absurd (Subsingleton.elim j k) hjk,
      fun e he e' he' => hP.inter e (hsub he) e' (hsub he')⟩
  have hc₁ : (polyLink 1 (200000 : ℝ)⁻¹ [bandMovedCores.getD i []]).carrier ⊆
      (rectBoundary x₀ x₁ y z₀ z₁)ᶜ :=
    heq ▸ fun x ⟨e, he, hx⟩ => hc ⟨e, hsub he, hx⟩
  obtain ⟨-, hT, -, hTL⟩ := IsRoundedWithin.of_run hs hU hsafe (S := [bandMovedCores.getD i []])
    (n := 1) rfl hP₁ hc₁ hrun hst
  obtain ⟨L', hiso, -, hbox⟩ := exists_boxes (A := fun _ => A) (B := fun _ => B)
    (x₀ := fun _ => x₀) (x₁ := fun _ => x₁) hT (hTL _ (heq ▸ hL.component hU hP hc i))
    (fun _ => univ) (fun _ => isOpen_univ) (fun _ _ _ => subset_univ _)
    (fun j => by rwa [Subsingleton.elim j 0]) (fun _ => hy) (fun _ => hcross)
    (fun j => by rwa [Subsingleton.elim j 0])
  obtain ⟨a, b, y₀, y₁, hab, hy', hmono, hin, honly⟩ := hbox 0
  suffices key : ∀ U, (L.component i).complementOf Finset.univ = U →
      ∀ (h : rectBoundary x₀ x₁ y z₀ z₁ ⊆ (U : Set E3)) (p : U)
        (φ : FundamentalGroup U p →* G), KillsLoop φ (rectLoopIn h) → φ = 1 from
    key _ (complementOf_component L i) h p φ hk
  rintro U rfl h p φ hk
  obtain ⟨e, he, htr⟩ := hiso.symm.exists_transport
  have hmem : ∀ j t, L' j t ∈ (rectBoundary x₀ x₁ y z₀ z₁)ᶜ := by
    obtain ⟨F, -, hF₀, -, hFm⟩ := hiso
    exact fun j t => hF₀ ▸ hFm 0 j t
  have h' := rectBoundary_subset_complementOf_of_forall hmem Finset.univ
  obtain ⟨T₀⟩ := Knot.Tube.nonempty (L.component i)
  have := isPathConnected_iff_pathConnectedSpace.1 (T₀.isPathConnected_complementOf Finset.univ)
  obtain ⟨ψ, rfl, hkψ⟩ := exists_monoidHom_of_homotopic (complementOfHomeomorph e he Finset.univ)
    (htr _ h h') φ hk
  obtain ⟨T'⟩ := Knot.Tube.nonempty L'
  rw [eq_one_of_killsLoop_component T' 0 hmono hin honly hab hy' h' ψ hkψ]
  rfl

set_option maxRecDepth 100000 in
/-- **The group of the first core alone** is normally generated by the loop of the handle. -/
theorem eq_one_first {L : Link (𝓡 3) E3 2}
    (hL : IsRoundedWithin pairRimsᶜ (polyLink 2 (200000 : ℝ)⁻¹ bandMovedCores) L)
    (h : rectBoundary (-48) 551 (7085/2) (-3/2) (3/2) ⊆ (L.complementOf {0} : Set E3))
    {G : Type*} [Group G] {p : L.complementOf {0}}
    (φ : FundamentalGroup (L.complementOf {0}) p →* G) (hk : KillsLoop φ (rectLoopIn h)) :
    φ = 1 := by
  have hsub : pairRimsᶜ ⊆ (rectBoundary (-48) 551 (7085/2) (-3/2) (3/2))ᶜ :=
    compl_subset_compl.2 subset_union_left
  refine eq_one_of_component_run (hL.mono hsub) (carrier_subset.trans hsub) 0
    triangle_subset_handle bandFirst_run bandFirst_safe
    (A := point (200000 : ℝ)⁻¹ (50400013, 709999830, 217))
    (B := point (200000 : ℝ)⁻¹ (124000013, 342000030, 43919)) ?_ ?_ ?_ ?_ h φ hk
  · simp [polyLink, bandFirstTriangles, edgeList]
  · exact Or.inr ⟨by norm_num, by norm_num⟩
  · rintro p ⟨α, β, hα, hβ, hs, rfl⟩ hp
    simp [point] at hp ⊢
    and_intros <;> linarith
  · intro e he hne
    simp [polyLink, bandFirstTriangles, edgeList] at he
    rcases he with rfl | rfl | rfl
    · exact absurd rfl hne
    all_goals
      rintro p ⟨α, β, hα, hβ, hs, rfl⟩ hp
      simp [point] at hp ⊢
      intros
      linarith

set_option maxRecDepth 100000 in
/-- **The group of the second core alone** is normally generated by the loop of the band. -/
theorem eq_one_second {L : Link (𝓡 3) E3 2}
    (hL : IsRoundedWithin pairRimsᶜ (polyLink 2 (200000 : ℝ)⁻¹ bandMovedCores) L)
    (h : rectBoundary (669/2) 471 (6485/2) (-3/2) (3/2) ⊆ (L.complementOf {1} : Set E3))
    {G : Type*} [Group G] {p : L.complementOf {1}}
    (φ : FundamentalGroup (L.complementOf {1}) p →* G) (hk : KillsLoop φ (rectLoopIn h)) :
    φ = 1 := by
  have hsub : pairRimsᶜ ⊆ (rectBoundary (669/2) 471 (6485/2) (-3/2) (3/2))ᶜ :=
    compl_subset_compl.2 subset_union_right
  refine eq_one_of_component_run (hL.mono hsub) (carrier_subset.trans hsub) 1
    triangle_subset_band bandSecond_run bandSecond_safe
    (A := point (200000 : ℝ)⁻¹ (94445247, 648200029, -62988))
    (B := point (200000 : ℝ)⁻¹ (80441010, 649999998, -1071008)) ?_ ?_ ?_ ?_ h φ hk
  · simp [polyLink, bandSecondTriangles, edgeList]
  · exact Or.inl ⟨by norm_num, by norm_num⟩
  · rintro p ⟨α, β, hα, hβ, hs, rfl⟩ hp
    simp [point] at hp ⊢
    and_intros <;> linarith
  · intro e he hne
    simp [polyLink, bandSecondTriangles, edgeList] at he
    rcases he with rfl | rfl | rfl
    on_goal 3 => exact absurd rfl hne
    all_goals
      rintro p ⟨α, β, hα, hβ, hs, rfl⟩ hp
      simp [point] at hp ⊢
      intros
      linarith

/-- The homeomorphisms of the complements commute with the inclusions on loops. -/
theorem map_inclusionOf_complementOfHomeomorph {L L' : Link (𝓡 3) E3 2} (e : E3 ≃ₜ E3)
    (he : ∀ i t, e (L i t) = L' i t) {S S' : Finset (Fin 2)} (h : S ⊆ S')
    (p : L.complementOf S') (γ : FundamentalGroup (L.complementOf S') p) :
    FundamentalGroup.map (L'.inclusionOf h) (complementOfHomeomorph e he S' p)
        (FundamentalGroup.map (toContinuousMap (complementOfHomeomorph e he S')) p γ) =
      FundamentalGroup.map (toContinuousMap (complementOfHomeomorph e he S)) (L.inclusionOf h p)
        (FundamentalGroup.map (L.inclusionOf h) p γ) := by
  induction γ using Quotient.inductionOn with
  | _ l => exact congrArg (Quotient.mk _) (Path.ext (funext fun _ => rfl))

set_option maxRecDepth 100000 in
/-- **Splitting at the band**: a homomorphism of the group of the two cores that kills the loop
round the band's rectangle is a product of homomorphisms of the groups of the cores alone. -/
theorem exists_split {L : Link (𝓡 3) E3 2}
    (hL : IsRoundedWithin pairRimsᶜ (polyLink 2 (200000 : ℝ)⁻¹ bandMovedCores) L)
    (h : rectBoundary (669/2) 471 (6485/2) (-3/2) (3/2) ⊆ (L.complementOf Finset.univ : Set E3))
    {G : Type*} [Group G] {p : L.complementOf Finset.univ}
    (φ : FundamentalGroup (L.complementOf Finset.univ) p →* G) (hk : KillsLoop φ (rectLoopIn h)) :
    ∃ (φ₀ : FundamentalGroup (L.complementOf {0})
        (L.inclusionOf (Finset.subset_univ {0}) p) →* G)
      (φ₁ : FundamentalGroup (L.complementOf {1})
        (L.inclusionOf (Finset.subset_univ {1}) p) →* G),
      ∀ γ, φ γ = φ₀ (FundamentalGroup.map (L.inclusionOf (Finset.subset_univ {0})) p γ) *
        φ₁ (FundamentalGroup.map (L.inclusionOf (Finset.subset_univ {1})) p γ) := by
  have hs : (0 : ℝ) < (200000 : ℝ)⁻¹ := by norm_num
  have hsub : pairRimsᶜ ⊆ (rectBoundary (669/2) 471 (6485/2) (-3/2) (3/2))ᶜ :=
    compl_subset_compl.2 subset_union_right
  have hU := (isClosed_rectBoundary (669/2) 471 (6485/2) (-3/2) (3/2)).isOpen_compl
  obtain ⟨-, hT, -, hTL⟩ := IsRoundedWithin.of_run hs hU triangle_subset_band (n := 2)
    (S := bandMovedCores) rfl
    (embedded_bandMovedCores hs) (carrier_subset.trans hsub) bandPair_run bandPair_safe
  have h0 : Continuous fun p : E3 => p 0 := PiLp.continuous_apply 2 _ 0
  obtain ⟨L', hiso, hside, hbox⟩ : _ := by
    refine exists_boxes (y := 6485/2) (z₀ := -3/2) (z₁ := 3/2)
      (A := ![point (200000 : ℝ)⁻¹ (72023459, 649868747, -170436),
        point (200000 : ℝ)⁻¹ (87298978, 646165508, 696557)])
      (B := ![point (200000 : ℝ)⁻¹ (81767738, 642104066, -357307),
        point (200000 : ℝ)⁻¹ (86465487, 649414740, -350784)])
      (x₀ := ![669/2, 420]) (x₁ := ![420, 471]) hT (hTL _ (hL.mono hsub))
      ![{p | p 0 < 420}, {p | 420 < p 0}] (fun i => ?_) (fun i e he => ?_) (fun i => ?_)
      (fun i => ?_) (fun i => ?_) (fun i e he hne => ?_)
    · fin_cases i
      exacts [isOpen_lt h0 continuous_const, isOpen_lt continuous_const h0]
    · fin_cases i <;> simp [polyLink, bandPairTriangles, edgeList] at he <;>
        rcases he with rfl | rfl | rfl
      all_goals
        rintro p ⟨α, β, hα, hβ, hsum, rfl⟩
        simp [point]
        linarith
    · fin_cases i <;> simp [polyLink, bandPairTriangles, edgeList]
    · fin_cases i
      · exact Or.inr ⟨by norm_num, by norm_num⟩
      · exact Or.inl ⟨by norm_num, by norm_num⟩
    · fin_cases i
      all_goals
        rintro p ⟨α, β, hα, hβ, hsum, rfl⟩ hp
        simp [point] at hp ⊢
        and_intros <;> linarith
    · fin_cases i <;> simp [polyLink, bandPairTriangles, edgeList] at he <;>
        rcases he with rfl | rfl | rfl
      on_goal 6 => exact absurd rfl hne
      on_goal 3 => exact absurd rfl hne
      all_goals
        rintro p ⟨α, β, hα, hβ, hsum, rfl⟩ hp
        simp [point] at hp ⊢
        intros
        linarith
  obtain ⟨a₀, b₀, u₀, v₀, hab₀, hy₀, hmono₀, hin₀, honly₀⟩ := hbox 0
  obtain ⟨a₁, b₁, u₁, v₁, hab₁, hy₁, hmono₁, hin₁, honly₁⟩ := hbox 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hin₀ honly₀ hin₁ honly₁
  have hhalf : ∀ (i : Fin 2) {x x' a b u v : ℝ}, x ≤ x' → 6485/2 ∈ Icc u v →
      (∀ t ∈ Icc a b, L' i t 0 ∈ Ioo x x' ∧ L' i t 2 ∈ Ioo (-3/2) (3/2)) →
      (∀ t, L' i t 0 ∈ Icc x x' → L' i t 1 ∈ Icc u v → L' i t 2 ∈ Icc (-3/2) (3/2) →
        ∃ s ∈ Icc a b, L' i t = L' i s) →
      rectBoundary x x' (6485/2) (-3/2) (3/2) ⊆ (L'.complementOf {i} : Set E3) :=
    fun i x x' a b u v hx hy hin honly => rectBoundary_subset_complementOf (i := i)
      (fun j hj => Finset.mem_singleton.1 hj ▸ honly) hy (left_mem_Icc.2 hx) (right_mem_Icc.2 hx)
      (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num)) fun s hs _ => hin s hs
  have hl := hhalf 0 (by norm_num) hy₀ hin₀ honly₀
  have hr := hhalf 1 (by norm_num) hy₁ hin₁ honly₁
  obtain ⟨T⟩ := Knot.Tube.nonempty L
  obtain ⟨T'⟩ := Knot.Tube.nonempty L'
  have hround : IsRoundedBy (polyLink 2 (200000 : ℝ)⁻¹ bandMovedCores) L' :=
    ((hL.mono hsub).trans_isotopicWithin hiso.symm).isRoundedBy
  have hmem : ∀ j t, L' j t ∈ (rectBoundary (669/2) 471 (6485/2) (-3/2) (3/2))ᶜ := by
    obtain ⟨F, -, hF₀, -, hFm⟩ := hiso
    exact fun j t => hF₀ ▸ hFm 0 j t
  have h' := rectBoundary_subset_complementOf_of_forall hmem Finset.univ
  obtain ⟨e, he, htr⟩ := hiso.symm.exists_transport
  have := isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_complementOf Finset.univ)
  obtain ⟨ψ, rfl, hkψ⟩ := exists_monoidHom_of_homotopic (complementOfHomeomorph e he Finset.univ)
    (htr _ h h') φ hk
  obtain ⟨ψ₀, ψ₁, hψ, -⟩ := exists_split_of_killsLoop T' (m := 420)
    (fun t => hside 0 t) (fun t => hside 1 t)
    (fundamentalGroup_complementOf_singleton_comm_of_isRoundedBy (Or.inl hround) 0)
    (fundamentalGroup_complementOf_singleton_comm_of_isRoundedBy (Or.inl hround) 1)
    (by norm_num) (by norm_num) h' hl hr
    (fun ψ' hk' => eq_one_of_killsLoop_component T' 0 hmono₀ hin₀ honly₀ hab₀ hy₀ hl ψ' hk')
    (fun ψ' hk' => eq_one_of_killsLoop_component T' 1 hmono₁ hin₁ honly₁ hab₁ hy₁ hr ψ' hk')
    ψ hkψ
  let E := fun S => toContinuousMap (complementOfHomeomorph e he S)
  refine ⟨ψ₀.comp (FundamentalGroup.map (E {0}) (L.inclusionOf (Finset.subset_univ {0}) p)),
    ψ₁.comp (FundamentalGroup.map (E {1}) (L.inclusionOf (Finset.subset_univ {1}) p)),
    fun γ => ?_⟩
  rw [MonoidHom.comp_apply, hψ]
  exact congrArg₂ (· * ·)
    (congrArg ψ₀ (map_inclusionOf_complementOfHomeomorph e he (Finset.subset_univ {0}) p γ))
    (congrArg ψ₁ (map_inclusionOf_complementOfHomeomorph e he (Finset.subset_univ {1}) p γ))

end BandMoved

open BandMoved

set_option maxRecDepth 100000 in
/-- **The group of the cores with the bore of the band moved dies with two rectangle loops**: a
homomorphism that kills the loops round the rectangles of the handle and of the band is
trivial. -/
theorem eq_one_of_bandMoved {L : Link (𝓡 3) E3 2}
    (hL : IsRoundedWithin pairRimsᶜ (polyLink 2 (200000 : ℝ)⁻¹ bandMovedCores) L)
    (hH : rectBoundary (-48) 551 (7085/2) (-3/2) (3/2) ⊆
      (L.complementOf Finset.univ : Set E3))
    (hb : rectBoundary (669/2) 471 (6485/2) (-3/2) (3/2) ⊆
      (L.complementOf Finset.univ : Set E3))
    {G : Type*} [Group G] {p : L.complementOf Finset.univ}
    (φ : FundamentalGroup (L.complementOf Finset.univ) p →* G)
    (hkH : KillsLoop φ (rectLoopIn hH)) (hkb : KillsLoop φ (rectLoopIn hb)) : φ = 1 := by
  have hs : (0 : ℝ) < (200000 : ℝ)⁻¹ := by norm_num
  obtain ⟨φ₀, φ₁, hφ⟩ := exists_split hL hb φ hkb
  obtain ⟨T⟩ := Knot.Tube.nonempty L
  have := isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_complementOf Finset.univ)
  have hH₀ := hH.trans (L.complementOf_anti (Finset.subset_univ ({0} : Finset (Fin 2))))
  have hH₁ := hH.trans (L.complementOf_anti (Finset.subset_univ ({1} : Finset (Fin 2))))
  have hb₁ := hb.trans (L.complementOf_anti (Finset.subset_univ ({1} : Finset (Fin 2))))
  -- the loop of the handle dies in the group of the second core
  have hsub : pairRimsᶜ ⊆ (rectBoundary (-48) 551 (7085/2) (-3/2) (3/2))ᶜ :=
    compl_subset_compl.2 subset_union_left
  obtain ⟨ℓ, hℓ, hnull⟩ := (hL.mono hsub).exists_nullhomotopic
    (isClosed_rectBoundary _ _ _ _ _).isOpen_compl (embedded_bandMovedCores hs)
    (carrier_subset.trans hsub) 1
    (fun A B C h => triangle_subset_handle A B C
      (clearOf_of_clearFastB (by norm_num) (by norm_num) h)) bandSecond_contracts
  have hdead : KillsLoop φ₁ (rectLoopIn hH₁) := killsLoop_rectLoopIn_of_null 1
    (fundamentalGroup_complementOf_singleton_comm_of_isRoundedBy (Or.inl hL.isRoundedBy) 1)
    hH₁ ℓ hℓ hnull φ₁
  -- so the first factor is trivial, and then the second
  have h₀ : φ₀ = 1 := by
    obtain ⟨g, hg⟩ := exists_representsLoop p (rectLoopIn hH)
    refine eq_one_first hL hH₀ φ₀
      (KillsLoop.of_representsLoop (hg.map (L.inclusionOf (Finset.subset_univ {0}))) ?_)
    have hd : φ₁ (FundamentalGroup.map (L.inclusionOf (Finset.subset_univ {1})) p g) = 1 :=
      hdead _ (hg.map (L.inclusionOf (Finset.subset_univ {1})))
    have := hkH g hg
    rwa [hφ, hd, mul_one] at this
  have h₁ : φ₁ = 1 := by
    obtain ⟨g, hg⟩ := exists_representsLoop p (rectLoopIn hb)
    refine eq_one_second hL hb₁ φ₁
      (KillsLoop.of_representsLoop (hg.map (L.inclusionOf (Finset.subset_univ {1}))) ?_)
    have := hkb g hg
    rwa [hφ, h₀, MonoidHom.one_apply, one_mul] at this
  exact MonoidHom.ext fun γ => by simp [hφ γ, h₀, h₁]

end FarFloer.HaydenSundberg

end
