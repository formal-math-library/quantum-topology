/-
Tests for the torus-stable cover of the varieties of Cautis and Kamnitzer.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Charts
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Ambient.Charts
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.Coordinates
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.Cover
import Canon.Lemmas.StatementNotions.EquivariantSheaf.CoverScheme.ChartPoints
import Canon.Lemmas.StatementNotions.EquivariantSheaf.ProjectiveBundle

/-!
# Tests for `chartDiagram`

The charts glue to the scheme of chains with its torus action, which is smooth of dimension `n` and
projective; it does not depend on the size of the blocks, and forgetting the last member makes
`Y_{n+1}` a bundle of projective lines over `Y_n`.

The algebra on a set of charts has as points the chains lying in all of them, every chain lies in
some chart, restriction is restriction of chains, and the coordinates have the weights of the
action: the coordinate `x` of `⟨e₁ + x f₁⟩` has weight `w 0 - w 1`, which is `0` for the action
of page 4 and `2` for `t e_j = t^{2j} e_j`, `t f_j = t^{2j-2} f_j`.
-/

noncomputable section

namespace CautisKamnitzer.ChartsSanity

open LaurentPolynomial LaurentCoaction AlgebraicGeometry Chain FurtherTheory.EquivariantSheaf

variable {N n : ℕ} (hn : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ)

/-- The chart of one word. -/
abbrev single (v : Fin n → Fin 2) : ChartSet n := ⟨{v}, Finset.singleton_nonempty v⟩

/-- **The charts glue to `Y_n`**: the points of the glued scheme over every algebra are the chains,
it is smooth of dimension `n`, connected and projective, and an invertible element moves its points
by the given weights. -/
theorem exists_isTorusAction :
    (∃ P : PointsModel N n (toSpecComplex (chartDiagram hn d w)),
      IsTorusAction P d w (smulHom (chartDiagram hn d w)).left) ∧
    SmoothOfRelativeDimension n (toSpecComplex (chartDiagram hn d w)) ∧
    ConnectedSpace (coverScheme (chartDiagram hn d w)) ∧
    IsProjectiveOverComplex (toSpecComplex (chartDiagram hn d w)) :=
  have h := geometry_of_pointsModel hn
    (chartPointsModel hn d w)
  ⟨⟨_, isTorusAction_smulHom hn d w⟩, h.1, h.2.2⟩

/-- **The size of the blocks does not matter.** -/
theorem exists_map_of_le {M : ℕ} (h : N ≤ M) :
    ∃ φ : GradedRingDiagram.Map (chartDiagram hn d w) (chartDiagram (hn.trans h) d w),
      ∀ U, φ.base U = U ∧ Function.Bijective (φ.app U) :=
  ⟨ambientMap h hn (hn.trans h) d w, fun U => ⟨rfl, bijective_ambientMap_app h hn _ d w U⟩⟩

/-- **Forgetting the last member makes `Y_{n+1}` a bundle of projective lines over `Y_n`**: on the
chart of a word the functions are the polynomials in one coordinate over those of `Y_n`, and the
coordinates on the charts of two words with different last letters are inverse to each other. -/
theorem exists_projection (hn : n + 1 ≤ N) :
    ∃ (π : GradedRingDiagram.Map (chartDiagram hn d w) (chartDiagram (Nat.le_of_succ_le hn) d w))
      (x : ∀ (U : ChartSet (n + 1)) (u : Fin (n + 1) → Fin 2), u ∈ U.1 → chartOverlap hn U),
      (∀ U, (chartChain _ (π.base U)).map (π.app U).toRingHom = (chartChain hn U).truncate) ∧
      (∀ u, Function.Bijective (Polynomial.eval₂RingHom (π.app (single u)).toRingHom
        (x (single u) u (Finset.mem_singleton_self u)))) ∧
      ∀ U u u' hu hu', (∀ k : Fin n, u k.castSucc = u' k.castSucc) →
        u (Fin.last n) ≠ u' (Fin.last n) → x U u hu * x U u' hu' = 1 := by
  refine ⟨projection hn d w, fun U u hu => wordRatio hn hu (otherWord u), map_projectionHom hn,
    fun u => bijective_eval₂_wordRatio hn u d w, fun U u u' hu hu' h h' => ?_⟩
  have key (c c' : Fin 2) (h : c ≠ c') : c' = 1 - c := by decide +revert
  have h1 : u' = otherWord u := funext fun k => by
    induction k using Fin.lastCases with
    | last => simpa [otherWord] using key _ _ h'
    | cast k => rw [otherWord, Function.update_of_ne (Fin.castSucc_lt_last k).ne, h k]
  have h2 : otherWord u' = u := funext fun k => by
    induction k using Fin.lastCases with
    | last => simpa [otherWord] using (key _ _ h'.symm).symm
    | cast k => rw [otherWord, Function.update_of_ne (Fin.castSucc_lt_last k).ne, h k]
  subst h1
  show _ * wordRatio hn hu' (otherWord (otherWord u)) = 1
  rw [h2]
  exact wordRatio_otherWord_mul hn hu hu'

/-- The points of the algebra on `U` are the chains framed by all its words. -/
theorem ring_points (U : ChartSet n) (A : Type) [CommRing A] [Algebra ℂ A] :
    (∀ (φ : (chartDiagram hn d w).ring U →ₐ[ℂ] A), ∀ v ∈ U.1,
        ((chartChain hn U).map φ.toRingHom).IsFramedBy (wordFrame hn v)) ∧
      ∀ L : Chain A N n, (∀ v ∈ U.1, L.IsFramedBy (wordFrame hn v)) →
        ∃! φ : (chartDiagram hn d w).ring U →ₐ[ℂ] A, (chartChain hn U).map φ.toRingHom = L :=
  ⟨fun φ v hv => ((isUniversalFor_chartChain hn U).1 _ (Finset.mem_image_of_mem _ hv)).map _,
    fun L hL => (isUniversalFor_chartChain hn U).2 A L fun s hs => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hs
      exact hL v hv⟩

/-- Every chain of subspaces lies in one of the charts. -/
theorem exists_chart (L : Chain ℂ N n) :
    ∃ (v : Fin n → Fin 2) (φ : (chartDiagram hn d w).ring (single v) →ₐ[ℂ] ℂ),
      (chartChain hn (single v)).map φ.toRingHom = L := by
  obtain ⟨u, hu⟩ := exists_word_of_isLocalRing hn L
  refine ⟨fun k => u k, ((ring_points hn d w (single _) ℂ).2 L fun v hv i => ?_).exists⟩
  obtain rfl := Finset.mem_singleton.1 hv
  rw [wordFrame, stackFrame, stack_congr _ fun l hl => dif_pos (Nat.lt_of_lt_of_le hl
    (Nat.le_of_lt_succ i.2))]
  exact hu i

/-- Restriction carries the universal chain to the universal chain. -/
theorem map_res {U V : ChartSet n} (h : U ≤ V) :
    (chartChain hn U).map ((chartDiagram hn d w).res h).toRingHom = chartChain hn V :=
  map_chartRes hn h

/-- The restriction and the coaction are the only maps with their universal chains. -/
theorem res_coaction_unique {U V : ChartSet n} (h : U ≤ V) :
    (∀ φ : (chartDiagram hn d w).ring U →ₐ[ℂ] (chartDiagram hn d w).ring V,
      (chartChain hn U).map φ.toRingHom = chartChain hn V → φ = (chartDiagram hn d w).res h) ∧
    ∀ ρ : (chartDiagram hn d w).ring U →ₐ[ℂ] ((chartDiagram hn d w).ring U)[T;T⁻¹],
      (chartChain hn U).map ρ.toRingHom = ((chartChain hn U).map C).scale
          ((isWeight_neg_torusWeight d w).isShiftCompatible (unitT (chartOverlap hn U))) →
        ρ = (chartDiagram hn d w).coaction U :=
  ⟨fun φ hφ => (isUniversalFor_chartChain hn U).algHom_ext (hφ.trans (map_chartRes hn h).symm),
    fun ρ hρ => (isUniversalFor_chartChain hn U).algHom_ext
      (hρ.trans (chartCoaction_spec hn d w U).1.symm)⟩

/-- The entry `(x, r)` of a frame matrix at `s` has the weight of `s r` less that of `x`. -/
theorem frameMatrix_mem_piece (U : ChartSet n) {i : Fin (n + 1)}
    {s : Fin (i : ℕ) → Fin 2 × Fin N}
    {M : Matrix (Fin 2 × Fin N) (Fin (i : ℕ)) ((chartDiagram hn d w).ring U)}
    (hM : ((chartChain hn U).space i).IsFrameMatrix s M) (x : Fin 2 × Fin N) (r : Fin (i : ℕ)) :
    M x r ∈ (chartDiagram hn d w).piece U (torusWeight d w (s r) - torusWeight d w x) := by
  have h := Chain.frameMatrix_mem_piece (isWeight_neg_torusWeight d w)
    (chartCoaction_spec hn d w U).1 hM x r
  rwa [neg_sub_neg] at h

/-- **`z` has the weight `-d`**, so `2` for the action of page 4: the columns of a frame matrix are
vectors of the weights of their basis vectors, and `z` adds `-d` to the weights. -/
theorem shift_frameMatrix_mem_piece (U : ChartSet n) {i : Fin (n + 1)}
    {s : Fin (i : ℕ) → Fin 2 × Fin N}
    {M : Matrix (Fin 2 × Fin N) (Fin (i : ℕ)) ((chartDiagram hn d w).ring U)}
    (hM : ((chartChain hn U).space i).IsFrameMatrix s M) (x : Fin 2 × Fin N) (r : Fin (i : ℕ)) :
    shift _ N (fun y => M y r) x ∈
      (chartDiagram hn d w).piece U (torusWeight d w (s r) - d - torusWeight d w x) := by
  obtain ⟨b, j⟩ := x
  by_cases h : (j : ℕ) + 1 < N
  · rw [shift_apply_of_lt _ b j h]
    convert frameMatrix_mem_piece hn d w U hM (b, ⟨j + 1, h⟩) r using 2
    simp only [torusWeight]
    push_cast
    ring
  · rw [shift_apply_of_le _ b j (Nat.not_lt.1 h)]
    exact zero_mem _

/-- On the chart of `e₁` of `ℙ¹` the coordinate is a non-zero function of weight `w 0 - w 1`. -/
theorem exists_coordinate :
    ∃ x : (chartDiagram (N := 1) le_rfl d w).ring (single fun _ : Fin 1 => 0),
      x ≠ 0 ∧ x ∈ (chartDiagram (N := 1) le_rfl d w).piece _ (w 0 - w 1) := by
  obtain ⟨M, hM⟩ := (isUniversalFor_chartChain (N := 1) le_rfl (single fun _ : Fin 1 => 0)).1 _
    (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)) 1
  have r : Fin ((1 : Fin 2) : ℕ) := ⟨0, Nat.one_pos⟩
  refine ⟨M (1, 0) r,
    (isUniversalFor_chartChain le_rfl _).frameMatrix_ne_zero hM _ _, ?_⟩
  have h := frameMatrix_mem_piece le_rfl d w _ hM (1, 0) r
  have hs : wordFrame (N := 1) le_rfl (fun _ : Fin 1 => 0) 1 r = (0, 0) := by
    refine Prod.ext ?_ (Subsingleton.elim _ _)
    simp [wordFrame, stackFrame, stack]
  rw [hs] at h
  simpa [torusWeight] using h

/-- Its weight is `0` for the action of page 4, and `2` for the action with weights `2j` and
`2j - 2`; then it is not of weight zero. -/
theorem exists_coordinate_values :
    (∃ x : (chartDiagram (N := 1) le_rfl (-2) ![-2, -2]).ring (single fun _ : Fin 1 => 0),
      x ≠ 0 ∧ x ∈ (chartDiagram (N := 1) le_rfl (-2) ![-2, -2]).piece _ 0) ∧
    ∃ x : (chartDiagram (N := 1) le_rfl 2 ![2, 0]).ring (single fun _ : Fin 1 => 0),
      x ∈ (chartDiagram (N := 1) le_rfl 2 ![2, 0]).piece _ 2 ∧
        x ∉ (chartDiagram (N := 1) le_rfl 2 ![2, 0]).piece _ 0 := by
  refine ⟨by simpa using exists_coordinate (-2) ![-2, -2], ?_⟩
  obtain ⟨x, hx, h⟩ := exists_coordinate 2 ![2, 0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at h
  exact ⟨x, h, fun h0 => hx (eq_zero_of_mem_piece_of_ne h h0 (by norm_num))⟩

/-- With all weights zero the torus acts trivially. -/
theorem mem_piece_zero (U : ChartSet n) (f : (chartDiagram hn 0 0).ring U) :
    f ∈ (chartDiagram hn 0 0).piece U 0 :=
  (isUniversalFor_chartChain hn U).mem_piece_zero (isWeight_neg_torusWeight 0 0)
    (fun x y => by simp [torusWeight]) (chartCoaction_spec hn 0 0 U).1 f

/-- The intersection of two charts is smaller: the line `⟨e₁⟩` lies in the first chart only. -/
theorem exists_not_in_intersection :
    ∃ L : Chain ℂ 1 1,
      (∃ φ : (chartDiagram (N := 1) le_rfl d w).ring (single fun _ : Fin 1 => 0) →ₐ[ℂ] ℂ,
        (chartChain le_rfl _).map φ.toRingHom = L) ∧
      ∀ U : ChartSet 1, (fun _ => 1) ∈ U.1 →
        ∀ φ : (chartDiagram (N := 1) le_rfl d w).ring U →ₐ[ℂ] ℂ,
          (chartChain le_rfl U).map φ.toRingHom ≠ L := by
  have hs (c : Fin 2) (r : Fin ((1 : Fin 2) : ℕ)) :
      (wordFrame (N := 1) le_rfl (fun _ : Fin 1 => c) 1 r).1 = c := by
    simp [wordFrame, stackFrame, stack]
  obtain ⟨L, hL, -, hL'⟩ := exists_chain_line (fun p => if p.1 = 0 then 1 else 0)
    (s := wordFrame le_rfl fun _ : Fin 1 => 0) fun r => if_pos (hs 0 r)
  refine ⟨L, ((ring_points le_rfl d w (single _) ℂ).2 L fun v hv => ?_).exists,
    fun U hU φ hφ => ?_⟩
  · obtain rfl := Finset.mem_singleton.1 hv
    exact hL _ fun r => if_pos (hs 0 r)
  · exact hL' _ (fun r => if_neg (by rw [hs 1 r]; decide))
      (hφ ▸ (ring_points le_rfl d w U ℂ).1 φ _ hU)

/-- `Y₀` is a point. -/
theorem ring_zero (U : ChartSet 0) :
    Function.Bijective (algebraMap ℂ ((chartDiagram (Nat.zero_le N) d w).ring U)) := by
  obtain ⟨L⟩ : Nonempty (Chain ℂ N 0) :=
    ⟨{ space := fun _ => ⊥
       space_zero := rfl
       le_succ := fun i => i.elim0
       map_shift_le := fun i => i.elim0
       finite_quotient := fun _ => inferInstance
       projective_quotient := fun _ => inferInstance
       rankAtStalk_quotient := fun i q => by
        obtain rfl := Fin.fin_one_eq_zero i
        rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id,
          (Submodule.quotEquivOfEqBot _ rfl).finrank_eq, Module.finrank_pi, card_index,
          Fin.val_zero, add_zero] }⟩
  have hU := isUniversalFor_chartChain (Nat.zero_le N) U
  obtain ⟨φ, -, -⟩ := hU.2 ℂ L fun s _ i => by
    obtain rfl := Fin.fin_one_eq_zero i
    rw [L.space_zero]
    exact ⟨0, Matrix.ext fun r => r.elim0, by rw [Matrix.mulVecLin_zero, LinearMap.range_zero]⟩
  have := Chain.subsingleton_zero (A := (chartDiagram (Nat.zero_le N) d w).ring U) (N := N)
  have h : (Algebra.ofId ℂ _).comp φ = AlgHom.id ℂ ((chartDiagram (Nat.zero_le N) d w).ring U) :=
    hU.algHom_ext (Subsingleton.elim _ _)
  exact ⟨Function.LeftInverse.injective (g := φ) fun a => φ.commutes a,
    fun x => ⟨φ x, DFunLike.congr_fun h x⟩⟩

/-- There is one open for every non-empty set of the `2 ^ n` charts: two charts and their
intersection for `Y_1`, fifteen opens for `Y_2`. -/
theorem natCard_chartSet : Nat.card (ChartSet n) = 2 ^ 2 ^ n - 1 := by
  have h : Nat.card (ChartSet n) =
      ((Finset.univ : Finset (Finset (Fin n → Fin 2))).erase ∅).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext S
    simp [Finset.nonempty_iff_ne_empty]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  simp

/-- The intersection of two opens of the cover is an open of the cover: it is framed by the words
of both. -/
theorem exists_intersection (U V : ChartSet n) :
    ∃ W : ChartSet n, chartFrames hn W = chartFrames hn U ∪ chartFrames hn V :=
  ⟨⟨U.1 ∪ V.1, U.2.inl⟩, Finset.image_union _ _⟩

/-- The opens that lie in no other one are the charts, one for each word. -/
theorem isMin_iff (U : ChartSet n) : IsMin U ↔ ∃! v, v ∈ U.1 := by
  refine ⟨fun h => ?_, fun ⟨v, hv, h⟩ V hV => ?_⟩
  · obtain ⟨v, hv⟩ := U.2
    exact ⟨v, hv, fun u hu => Finset.mem_singleton.1
      (h (b := single v) (Finset.singleton_subset_iff.2 hv) hu)⟩
  · obtain ⟨u, hu⟩ := V.2
    intro x hx
    rwa [h x hx, ← h u (hV hu)]

/-- The only chart of `Y_0` is the only open of the cover. -/
theorem subsingleton_chartSet_zero : Subsingleton (ChartSet 0) :=
  ⟨fun U V => Subtype.ext (U.2.eq_univ.trans V.2.eq_univ.symm)⟩

end CautisKamnitzer.ChartsSanity

end
