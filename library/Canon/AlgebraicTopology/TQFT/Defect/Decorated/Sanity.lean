/-
Tests for decorated bordisms and decorated surfaces.
-/
import Canon.AlgebraicTopology.TQFT.Defect.Decorated
import Canon.AlgebraicTopology.TQFT.Defect.Incidence.Sanity
import Canon.Lemmas.TQFT.Defect.PlainSphere
import Canon.Lemmas.TQFT.Defect.SmoothMap

/-!
# Decorated bordisms in an example

Two bulk labels, two surface labels from the first to the second and lines between one surface of
each kind decorate the cylinder over the sphere with two points and two edges. The values of the
incidence maps and of the labels are computed, defect data without such lines decorate nothing
there, equivalence is an equivalence relation finer than that of stratified bordisms, separates
different labels of lines, of surfaces alone and of bulk alone, and equivalences are morphisms.
Around the spine of a book the folding lists the pages in their order, or the bulk if there are
none.
-/

noncomputable section

namespace OrientedStratified.Sanity

open Set Filter Topology TopologicalSpace SignedModel
open scoped OnePoint

open Stratification DefectSphere

/-- Each wall goes from the northern to the southern bulk stratum, and back with the other sign. -/
theorem sourceTarget_marked (k : Bool) :
    sourceTarget isAdmissible_marked (wallStratum k, 1) = (bulkStratum true, bulkStratum false) ∧
      sourceTarget isAdmissible_marked (wallStratum k, -1) =
        (bulkStratum false, bulkStratum true) := by
  have h := (sourceTarget_eq_iff isAdmissible_marked (wallStratum k, 1)
    (bulkStratum true, bulkStratum false)).2 (isSourceTarget_example k)
  exact ⟨h, by rw [sourceTarget_neg, h]; rfl⟩

/-- Both lines fold to the wall over the positive edge with sign `-` and the other with `+`. -/
theorem foldingMap_marked (k : Bool) :
    foldingMap isAdmissible_marked (lineStratum k) =
      .inr (Cycle.ofList [(wallStratum true, -1), (wallStratum false, 1)]) := by
  refine (foldingMap_eq_iff isAdmissible_marked _ _).2 ?_
  cases k
  · have h := isFolding_line 1 (-1) 1 1 true
    have e : loopWord (slabSigns 1 (-1) 1 1 false true).1 (slabSigns 1 (-1) 1 1 false true).2
        (fun α : Fin 2 => wall (α = 0 : Bool)) =
          Cycle.ofList [(wall true, (-1 : ℤˣ)), (wall false, (1 : ℤˣ))] := by
      simp [loopWord, slabSigns, List.ofFn_succ]
      exact ⟨1, rfl⟩
    erw [e] at h
    exact h
  · exact isFolding_example

open scoped Classical in
/-- The labels by hemisphere, edge and point, with the copy `t` of the lines. -/
def markedLabels (t : Bool) : twoPhases.Decoration (Bord.cylinder marked) isAdmissible_marked where
  bulk T := decide (T = bulkStratum true)
  surface T := decide (T = wallStratum true)
  line s := (decide (s = lineStratum true), t)
  source_target T := by
    obtain ⟨k, rfl⟩ := surface_cases T
    rw [(sourceTarget_marked k).1]
    have : bulkStratum false ≠ bulkStratum true := fun h =>
      bulk_true_ne_false (congrArg Subtype.val h).symm
    simp [twoPhases, Prod.map, this]
  fold_line s := by
    obtain ⟨k, rfl⟩ := line_cases s
    rw [foldingMap_marked]
    have : wallStratum false ≠ wallStratum true := fun h =>
      wall_true_ne_false (congrArg Subtype.val h).symm
    simp [twoPhases, this]

/-- The sphere with two points and two edges, decorated. -/
def decoratedSphere (t : Bool) : twoPhases.DecoratedSurface where
  surface := marked
  hasStarDiscs := DefectSphere.hasStarDiscs 1 (-1) 1 1
  admissible := isAdmissible_marked
  decoration := markedLabels t

/-- There is a decorated surface with point strata and edges, and so a decorated bordism with
lines and walls. -/
theorem exists_decoratedBordism_with_lines :
    ∃ (M : Closed.{0} 2) (W : twoPhases.DecoratedBordism M M),
      (W.strat.stratum 1).Nonempty ∧ (W.strat.stratum 2).Nonempty := by
  refine ⟨marked, (decoratedSphere true).cylinder, ⟨(((0 : ℂ) : OnePoint ℂ), 0),
    subset_stratum_of_mem_strataOfDim (lineStratum true).2 ⟨rfl, trivial⟩⟩,
    ⟨(((1 : ℂ) : OnePoint ℂ), 0), subset_stratum_of_mem_strataOfDim (wallStratum true).2
      ⟨⟨1, by simp, rfl⟩, trivial⟩⟩⟩

/-- The cylinder over the sphere with two points and two edges is a decorated bordism: the point
strata of the ends are allowed and give lines. -/
theorem exists_decoratedBordism_marked :
    ∃ W : twoPhases.DecoratedBordism marked marked, W.toBord = Bord.cylinder marked :=
  ⟨(decoratedSphere true).cylinder, rfl⟩

/-- That sphere, point strata included, underlies a decorated surface. -/
theorem exists_decoratedSurface_marked :
    ∃ A : twoPhases.DecoratedSurface, A.surface = marked :=
  ⟨decoratedSphere true, rfl⟩

/-- A stratum of the surface carries the label of its product with the interval. -/
theorem label_decoratedSphere (t : Bool) :
    (decoratedSphere t).label 2 ⟨hemisphere true, by
        show _ ∈ (DefectSphere.strat 1 (-1) 1 1).strataOfDim 2
        rw [strataOfDim_two]; exact Or.inl rfl⟩ = true ∧
      (decoratedSphere t).label 1 ⟨edge false, by
        show _ ∈ (DefectSphere.strat 1 (-1) 1 1).strataOfDim 1
        rw [strataOfDim_one]; exact Or.inr rfl⟩ = false ∧
      (decoratedSphere t).label 0 ⟨pole true, by
        show _ ∈ (DefectSphere.strat 1 (-1) 1 1).strataOfDim 0
        rw [strataOfDim_zero]; exact Or.inl rfl⟩ = (true, t) := by
  exact ⟨@decide_eq_true _ (_) (Subtype.ext rfl),
    @decide_eq_false _ (_) fun h => wall_true_ne_false (congrArg Subtype.val h).symm,
    Prod.ext (@decide_eq_true _ (_) (Subtype.ext rfl)) rfl⟩

/-- Defect data all of whose lines avoid surfaces. -/
def bulkLines : DefectData₃.{0} where
  D3 := Bool
  D2 := Bool
  D1 := Bool
  source _ := true
  target _ := false
  fold x := .inl x
  fold_chain x c hc := by simp at hc

/-- Such data decorate neither this cylinder nor the surface. -/
theorem isEmpty_bulkLines :
    IsEmpty (bulkLines.Decoration (Bord.cylinder marked) isAdmissible_marked) ∧
      ∀ A : bulkLines.DecoratedSurface, A.surface ≠ marked := by
  have key : ∀ (ℓ : bulkLines.Decoration (Bord.cylinder marked) isAdmissible_marked), False := fun ℓ => by
    have h := ℓ.fold_line (lineStratum true)
    rw [foldingMap_marked] at h
    simp [bulkLines] at h
  refine ⟨⟨key⟩, fun A hA => ?_⟩
  obtain ⟨S, hS, hadm, ℓ⟩ := A
  dsimp only at hA
  subst hA
  exact key ℓ

/-- Reversing the orientation of a surface exchanges the two values of the source and target
map. -/
theorem sourceTarget_reversed {X : Type} [TopologicalSpace X] {S : Stratification halfSpace 3 X}
    (hS : S.IsAdmissible) (T : S.strataOfDim 2) (σ : ℤˣ) :
    sourceTarget hS (T, -σ) = (sourceTarget hS (T, σ)).swap :=
  sourceTarget_neg hS T σ

/-- An equivalence can be realised by a map of the carriers that fixes both boundary
parametrisations. -/
theorem equiv_fixes_boundary :
    ∀ (D : DefectData₃.{0}) (M N : Closed.{0} 2) (W W' : D.DecoratedBordism M N), W.Equiv W' →
      ∃ h : W.carrier ≃ₜ W'.carrier, (∀ x, W.strat.IsIsoAt W'.strat h x) ∧
        (∀ m, h (W.inCollar.toFun (m, halfLineZero)) = W'.inCollar.toFun (m, halfLineZero)) ∧
        ∀ n, h (W.outCollar.toFun (n, halfLineZero)) = W'.outCollar.toFun (n, halfLineZero) :=
  fun _ _ _ _ _ ⟨h, hh, _, _, hδ, hin, hout⟩ => ⟨h, hh, fun _ => hin _ hδ, fun _ => hout _ hδ⟩

variable {D : DefectData₃.{0}} {M N : Closed.{0} 2}

/-- Every decoration satisfies the chain law of defect data around each line. -/
theorem decoration_chain {W : Bord M N}
    {hS : W.strat.IsAdmissible} (ℓ : D.Decoration W hS) (s : W.strat.strataOfDim 1)
    {c : Cycle (W.strat.strataOfDim 2 × ℤˣ)} (hc : foldingMap hS s = .inr c) :
    c ≠ Cycle.nil ∧ (c.map (Prod.map ℓ.surface id)).Chain fun a b =>
      DefectData₃.signedEnd D.source D.target b = DefectData₃.signedEnd D.target D.source a := by
  have h := ℓ.fold_line s
  rw [hc] at h
  obtain ⟨h1, h2⟩ := D.fold_chain _ _ h
  exact ⟨fun h0 => h1 (by rw [h0]; rfl), h2⟩

/-- Equivalence of decorated bordisms is reflexive. -/
theorem decoratedEquiv_refl (W : D.DecoratedBordism M N) : W.Equiv W := by
  refine ⟨Homeomorph.refl _, fun x => isIsoAt_id _ x, ⟨?_, ?_, ?_⟩,
    1, one_pos, fun _ _ => rfl, fun _ _ => rfl⟩ <;>
    rintro T T' ⟨x, hx, hx'⟩ <;>
    exact congrArg _ (Subtype.ext (eq_of_mem_strataOfDim T.2 T'.2 hx hx'))

/-- Equivalence of decorated bordisms is symmetric. -/
theorem decoratedEquiv_symm {W W' : D.DecoratedBordism M N} (hW : W.Equiv W') : W'.Equiv W := by
  obtain ⟨h, hh, ⟨h3, h2, h1⟩, δ, hδ, hin, hout⟩ := hW
  refine ⟨h.symm, fun y => ?_, ⟨?_, ?_, ?_⟩, δ, hδ, fun p hp => ?_, fun p hp => ?_⟩
  · rw [← h.apply_symm_apply y]
    refine (hh (h.symm y)).of_comp_right (h.map_nhds_eq _) ?_
    exact (isIsoAt_id _ _).congr (Eventually.of_forall h.symm_apply_apply)
  · exact fun T T' ⟨y, hy, hy'⟩ => (h3 T' T ⟨h.symm y, hy', by rwa [h.apply_symm_apply]⟩).symm
  · exact fun T T' ⟨y, hy, hy'⟩ => (h2 T' T ⟨h.symm y, hy', by rwa [h.apply_symm_apply]⟩).symm
  · exact fun T T' ⟨y, hy, hy'⟩ => (h1 T' T ⟨h.symm y, hy', by rwa [h.apply_symm_apply]⟩).symm
  · rw [← hin p hp, h.symm_apply_apply]
  · rw [← hout p hp, h.symm_apply_apply]

/-- An equivalence of decorated bordisms is one of stratified bordisms. -/
theorem bordEquiv_of_decoratedEquiv {W W' : D.DecoratedBordism M N} (hW : W.Equiv W') :
    W.toBord.Equiv W'.toBord :=
  let ⟨h, hh, _, rest⟩ := hW
  ⟨h, hh, rest⟩

/-- The map of an equivalence is a morphism of decorated bordisms. -/
theorem equiv_isMorphism {W W' : D.DecoratedBordism M N} (hW : W.Equiv W') :
    ∃ f, W.IsMorphism W' f := by
  obtain ⟨h, hh, hlab, -⟩ := hW
  refine ⟨h, ⟨h.continuous, fun x hx hx' => hx ?_, fun x => (hh x).isSmoothMapAt W.neat⟩, hlab⟩
  obtain ⟨j, hj⟩ := exists_mem_stratum W.strat x
  obtain ⟨φ, hφ, hiso⟩ := (hh x).2 j hj
  have hφx : (φ ⟨x, hj⟩ : W'.carrier) = h x := hφ.self_of_nhds
  refine (W.neat j ⟨x, hj⟩).1 ((mem_interiorPoints_iff_of_isIsoAt
    (keepsInterior_smoothGroupoid) hiso).1 ?_)
  exact (W'.neat j _).2 (by rw [hφx]; exact hx')

/-- The identity is a morphism from a decorated bordism to itself. -/
theorem id_isMorphism (W : D.DecoratedBordism M N) : W.IsMorphism W id := by
  refine ⟨⟨continuous_id, mapsTo_id _, fun x => (isIsoAt_id _ x).isSmoothMapAt W.neat⟩, ?_, ?_, ?_⟩ <;>
    rintro T T' ⟨x, hx, hx'⟩ <;>
    exact congrArg _ (Subtype.ext (eq_of_mem_strataOfDim T.2 T'.2 hx hx'))

/-- The identity of a stratified bordism is a morphism. -/
theorem id_isMorphism_strat (W : Bord M N) : W.strat.IsMorphism W.strat id :=
  ⟨continuous_id, mapsTo_id _, fun x => (isIsoAt_id _ x).isSmoothMapAt W.neat⟩

/-- Different labels give inequivalent decorated bordisms, and the identity is no morphism
between them. -/
theorem not_equiv_of_labels :
    ¬ (decoratedSphere true).cylinder.Equiv (decoratedSphere false).cylinder ∧
      ¬ (decoratedSphere true).cylinder.IsMorphism (decoratedSphere false).cylinder id := by
  refine ⟨fun hW => ?_, fun ⟨_, _, _, h1⟩ => ?_⟩
  · obtain ⟨h, -, ⟨-, -, h1⟩, δ, hδ, hin, -⟩ := hW
    let p : marked.carrier × (Ici 0 : Set ℝ) := (((0 : ℂ) : OnePoint ℂ), halfLineZero)
    have hp := hin p hδ
    have hmem : (Bord.cylinder marked).inCollar.toFun p ∈ line true := ⟨rfl, trivial⟩
    have := h1 (lineStratum true) (lineStratum true) ⟨_, hmem, by
      show h _ ∈ line true
      rw [show h ((Bord.cylinder marked).inCollar.toFun p) =
        (Bord.cylinder marked).inCollar.toFun p from hp]
      exact hmem⟩
    simp [DefectData₃.DecoratedSurface.cylinder, decoratedSphere, markedLabels] at this
    exact absurd (congrArg Prod.snd this) (by decide)
  · have := h1 (lineStratum true) (lineStratum true)
      ⟨(((0 : ℂ) : OnePoint ℂ), 0), ⟨rfl, trivial⟩, ⟨rfl, trivial⟩⟩
    simp [DefectData₃.DecoratedSurface.cylinder, decoratedSphere, markedLabels] at this
    exact absurd (congrArg Prod.snd this) (by decide)

/-- The folding of the spine is the word of the pages read by the loop. -/
theorem foldingMap_book {p : ℕ} (hp : p ≠ 0) (ε : Fin p → ℤˣ) (η : ℤˣ) :
    foldingMap (isAdmissible_book p ε η) (bookSpine ε η) =
      .inr (loopWord ε η (bookPage ε η)) := by
  refine (foldingMap_eq_iff _ _ _).2 ⟨(bookSpine ε η).2, 0, ⟨rfl, rfl⟩, p, ε, η, _,
    isStarChart_book p ε η 0 ⟨rfl, rfl⟩, .inr ⟨hp, fun α => BookSpace.page α,
      fun α => (bookPage ε η α).2, ?_, Eventually.of_forall fun y α h => h⟩⟩
  rw [Sum.map_inr]
  refine congrArg Sum.inr ?_
  simp only [loopWord]
  split_ifs <;> simp [Cycle.map_coe, List.map_ofFn, List.map_reverse, Function.comp_def, bookPage]

/-- Around an upward spine three positive pages are listed counterclockwise with sign `-`, not in
the opposite order, and around a downward one clockwise with sign `+`. -/
theorem foldingMap_book_three :
    foldingMap (isAdmissible_book 3 (fun _ => 1) 1) (bookSpine (fun _ : Fin 3 => 1) 1) =
        .inr (Cycle.ofList [(bookPage (fun _ : Fin 3 => 1) 1 0, (-1 : ℤˣ)),
          (bookPage (fun _ : Fin 3 => 1) 1 1, -1), (bookPage (fun _ : Fin 3 => 1) 1 2, -1)]) ∧
      foldingMap (isAdmissible_book 3 (fun _ => 1) 1) (bookSpine (fun _ : Fin 3 => 1) 1) ≠
        .inr (Cycle.ofList [(bookPage (fun _ : Fin 3 => 1) 1 2, (-1 : ℤˣ)),
          (bookPage (fun _ : Fin 3 => 1) 1 1, -1), (bookPage (fun _ : Fin 3 => 1) 1 0, -1)]) ∧
      foldingMap (isAdmissible_book 3 (fun _ => 1) (-1)) (bookSpine (fun _ : Fin 3 => 1) (-1)) =
        .inr (Cycle.ofList [(bookPage (fun _ : Fin 3 => 1) (-1) 2, (1 : ℤˣ)),
          (bookPage (fun _ : Fin 3 => 1) (-1) 1, 1), (bookPage (fun _ : Fin 3 => 1) (-1) 0, 1)]) := by
  have e : ∀ η, foldingMap (isAdmissible_book 3 (fun _ => 1) η)
      (bookSpine (fun _ : Fin 3 => 1) η) = .inr (loopWord (fun _ : Fin 3 => 1) η
        (bookPage (fun _ : Fin 3 => 1) η)) := fun η => foldingMap_book three_ne_zero _ η
  refine ⟨?_, fun h => ?_, ?_⟩
  · rw [e]
    simp [loopWord, List.ofFn_succ]
  · rw [e] at h
    let P := bookPage (fun _ : Fin 3 => 1) 1
    have hP : ∀ i j : Fin 3, i ≠ j → P i ≠ P j := fun i j hij h => hij (bookPage_injective _ _ h)
    have h' : Cycle.ofList [(P 0, (-1 : ℤˣ)), (P 1, -1), (P 2, -1)] =
        Cycle.ofList [(P 2, (-1 : ℤˣ)), (P 1, -1), (P 0, -1)] := by
      simpa [loopWord, List.ofFn_succ, P] using Sum.inr_injective h
    obtain ⟨n, hn⟩ := Cycle.coe_eq_coe.1 h'
    rw [← List.rotate_mod] at hn
    have hlt : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
    simp only [List.length_cons, List.length_nil] at hn
    interval_cases hk : n % 3 <;>
      simp [List.rotate, hP 0 1 (by decide), hP 0 2 (by decide), hP 1 2 (by decide),
        hP 1 0 (by decide), hP 2 0 (by decide), hP 2 1 (by decide)] at hn
  · rw [e]
    simp [loopWord, List.ofFn_succ]

/-- Three pages around a spine are not read against the loop. -/
theorem foldingMap_book_not_reversed :
    ∀ h : (BookSpace.strat threePositive 1).toHalf.IsAdmissible,
      foldingMap h (bookSpine threePositive 1) ≠ .inr threePagesReversed :=
  fun _ => foldingMap_book_three.2.1

/-- A spine without pages folds to the bulk around it. -/
theorem foldingMap_book_zero :
    ∀ (ε : Fin 0 → ℤˣ) (η : ℤˣ) (β : (BookSpace.strat ε η).toHalf.strataOfDim 3),
      foldingMap (isAdmissible_book 0 ε η) (bookSpine ε η) = .inl β := fun ε η β => by
  refine (foldingMap_eq_iff _ _ _).2 ⟨(bookSpine ε η).2, 0, ⟨rfl, rfl⟩, 0, ε, η, _,
    isStarChart_book 0 ε η 0 ⟨rfl, rfl⟩, .inl ⟨rfl, β.1, β.2, rfl, ?_⟩⟩
  have hpre : IsPreconnected ((BookSpace.strat ε η).toHalf.stratum 3) := by
    have hset : (BookSpace.strat ε η).toHalf.stratum 3 =
        (fun v : ℝ × ℝ × ℝ => BookSpace.point (v.1 * Real.cos v.2.1) (v.1 * Real.sin v.2.1) v.2.2)
          '' (Ioi (0 : ℝ) ×ˢ (univ ×ˢ univ)) := by
      ext y
      refine BookSpace.mem_stratum_three.trans ⟨fun h => ?_, ?_⟩
      · let z : ℂ := ⟨y 0, y 1⟩
        have hz : z ≠ 0 := fun h0 => h.1 ⟨congrArg Complex.re h0, congrArg Complex.im h0⟩
        refine ⟨(‖z‖, z.arg, y 2), ⟨norm_pos_iff.2 hz, trivial, trivial⟩, PiLp.ext fun i => ?_⟩
        fin_cases i
        · simp [BookSpace.point, z]
        · simp [BookSpace.point, z]
        · simp [BookSpace.point]
      · rintro ⟨v, ⟨hv, -⟩, rfl⟩
        refine ⟨fun h => ?_, fun α => α.elim0⟩
        simp [BookSpace.point, (show 0 < v.1 from hv).ne'] at h
        simpa [h.1, h.2] using Real.sin_sq_add_cos_sq v.2.1
    rw [hset]
    exact ((convex_Ioi (0 : ℝ)).isPreconnected.prod (isPreconnected_univ.prod isPreconnected_univ)
      ).image _ (BookSpace.continuous_point (by fun_prop) (by fun_prop) (by fun_prop)).continuousOn
  obtain ⟨z, hz, hβ⟩ := β.2
  exact Eventually.of_forall fun y hy => hβ ▸ hpre.subset_connectedComponentIn hz Subset.rfl hy

/-- Around a line the target of each signed surface is the source of the next one. -/
theorem foldingMap_chain {X : Type} [TopologicalSpace X] {S : Stratification halfSpace 3 X}
    (hS : S.IsAdmissible) (s : S.strataOfDim 1) {c : Cycle (S.strataOfDim 2 × ℤˣ)}
    (hc : foldingMap hS s = .inr c) :
    c.Chain fun a b => (sourceTarget hS b).1 = (sourceTarget hS a).2 := by
  have h := isFolding_foldingMap hS s
  rw [hc, Sum.map_inr] at h
  have hch := h.chain
  rw [Cycle.chain_map] at hch
  refine hch.imp ?_
  rintro a b ⟨β, γ, δ, ha, hb⟩
  have ha' := (existsUnique_isSourceTarget hS a.2 a.1.2).unique
    (y₁ := ((sourceTarget hS a).1.1, (sourceTarget hS a).2.1)) (y₂ := (β, γ))
    (isSourceTarget_sourceTarget hS a) ha
  have hb' := (existsUnique_isSourceTarget hS b.2 b.1.2).unique
    (y₁ := ((sourceTarget hS b).1.1, (sourceTarget hS b).2.1)) (y₂ := (γ, δ))
    (isSourceTarget_sourceTarget hS b) hb
  exact Subtype.ext ((congrArg Prod.fst hb').trans (congrArg Prod.snd ha').symm)

/-- In every decoration of the example the source of a surface label is the label of the bulk
that the surface leaves. -/
theorem decoration_marked_bulk :
    ∀ ℓ : twoPhases.Decoration (Bord.cylinder marked) isAdmissible_marked,
      ℓ.bulk (bulkStratum true) = true ∧ ℓ.bulk (bulkStratum false) = false := fun ℓ => by
  have h := ℓ.source_target (wallStratum true)
  rw [(sourceTarget_marked true).1] at h
  simpa [twoPhases] using h

/-- In every decoration of the example the sign of a surface in the folding of a line is its sign
in the folding of the label. -/
theorem decoration_marked_surface :
    ∀ ℓ : twoPhases.Decoration (Bord.cylinder marked) isAdmissible_marked,
      ℓ.surface (wallStratum true) = true ∧ ℓ.surface (wallStratum false) = false := fun ℓ => by
  have h := ℓ.fold_line (lineStratum true)
  rw [foldingMap_marked] at h
  obtain ⟨n, hn⟩ := Cycle.coe_eq_coe.1 (Sum.inr_injective h)
  rw [← List.rotate_mod] at hn
  simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil] at hn
  have hlt : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
  simp only [twoPhases, Prod.map] at hn
  interval_cases hk : n % 2
  · simp only [List.rotate_zero, List.cons.injEq, Prod.mk.injEq] at hn
    exact ⟨hn.1.1.symm, hn.2.1.1.symm⟩
  · have h0 := congrArg (fun l => l.map Prod.snd) hn
    exact absurd h0 (by simp [List.rotate])

open scoped Classical in
/-- The walls of the twisted sphere labelled `t` and `!t`. -/
def twistedLabels (t : Bool) :
    oneBulk.Decoration (Bord.cylinder twisted) (isAdmissible_cylinder 1 (-1) 1 (-1)) where
  bulk _ := ()
  surface T := if T.1 = wall true then t else !t
  line _ := ()
  source_target _ := rfl
  fold_line s := by
    have hT : ∀ k, wall k ∈ (Bord.cylinder twisted).strat.strataOfDim 2 := fun k => by
      show _ ∈ (Bord.cylinder (sphere 1 (-1) 1 (-1))).strat.strataOfDim 2
      rw [strataOfDim_cylinder_two]
      cases k
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hfold : foldingMap (isAdmissible_cylinder 1 (-1) 1 (-1)) s =
        .inr (Cycle.ofList [(⟨wall true, hT true⟩, (-1 : ℤˣ)), (⟨wall false, hT false⟩, -1)]) := by
      refine (foldingMap_eq_iff _ _ _).2 ?_
      have hs : s.1 ∈ (Bord.cylinder (sphere 1 (-1) 1 (-1))).strat.strataOfDim 1 := s.2
      rw [strataOfDim_cylinder_one] at hs
      rcases hs with hs | hs <;> rw [hs]
      · have h := isFolding_line 1 (-1) 1 (-1) false
        have e : loopWord (slabSigns 1 (-1) 1 (-1) false false).1
            (slabSigns 1 (-1) 1 (-1) false false).2 (fun α : Fin 2 => wall (α = 0 : Bool)) =
              Cycle.ofList [(wall true, (-1 : ℤˣ)), (wall false, (-1 : ℤˣ))] := by
          simp [loopWord, slabSigns, List.ofFn_succ]
        erw [e] at h
        exact h
      · have h := isFolding_line 1 (-1) 1 (-1) true
        have e : loopWord (slabSigns 1 (-1) 1 (-1) false true).1
            (slabSigns 1 (-1) 1 (-1) false true).2 (fun α : Fin 2 => wall (α = 0 : Bool)) =
              Cycle.ofList [(wall true, (-1 : ℤˣ)), (wall false, (-1 : ℤˣ))] := by
          simp [loopWord, slabSigns, List.ofFn_succ]
          exact ⟨1, rfl⟩
        erw [e] at h
        exact h
    erw [hfold]
    refine congrArg Sum.inr ?_
    show (↑[(true, (-1 : ℤˣ)), (false, -1)] : Cycle (Bool × ℤˣ)) =
      ↑[(if wall true = wall true then t else !t, (-1 : ℤˣ)),
        (if wall false = wall true then t else !t, -1)]
    rw [if_pos rfl, if_neg fun h => wall_true_ne_false h.symm]
    cases t
    · exact Cycle.coe_eq_coe.2 ⟨1, rfl⟩
    · rfl

/-- The twisted cylinder, decorated. -/
def twistedBordism (t : Bool) : oneBulk.DecoratedBordism twisted twisted :=
  { Bord.cylinder twisted with
    admissible := isAdmissible_cylinder 1 (-1) 1 (-1)
    decoration := twistedLabels t }

/-- Bordisms whose surface labels alone differ are inequivalent and the identity is no morphism
between them. -/
theorem not_equiv_of_surface_labels :
    ¬ (twistedBordism true).Equiv (twistedBordism false) ∧
      ¬ (twistedBordism true).IsMorphism (twistedBordism false) id := by
  have hT : wall true ∈ (Bord.cylinder twisted).strat.strataOfDim 2 := by
    show _ ∈ (Bord.cylinder (sphere 1 (-1) 1 (-1))).strat.strataOfDim 2
    rw [strataOfDim_cylinder_two]
    exact Or.inl rfl
  refine ⟨fun ⟨h, _, ⟨_, h2, _⟩, δ, hδ, hin, _⟩ => ?_, fun ⟨_, _, h2, _⟩ => ?_⟩
  · let p : twisted.carrier × (Ici 0 : Set ℝ) := (((1 : ℂ) : OnePoint ℂ), halfLineZero)
    have hp := hin p hδ
    have hmem : (Bord.cylinder twisted).inCollar.toFun p ∈ wall true :=
      ⟨⟨1, by simp, rfl⟩, trivial⟩
    have := h2 ⟨_, hT⟩ ⟨_, hT⟩ ⟨_, hmem, by
      show h _ ∈ wall true
      rw [show h ((Bord.cylinder twisted).inCollar.toFun p) =
        (Bord.cylinder twisted).inCollar.toFun p from hp]
      exact hmem⟩
    simp only [twistedBordism, twistedLabels] at this
    erw [if_pos rfl, if_pos rfl] at this
    exact Bool.noConfusion this
  · have := h2 ⟨_, hT⟩ ⟨_, hT⟩
      ⟨(((1 : ℂ) : OnePoint ℂ), 0), ⟨⟨1, by simp, rfl⟩, trivial⟩, ⟨⟨1, by simp, rfl⟩, trivial⟩⟩
    simp only [twistedBordism, twistedLabels] at this
    erw [if_pos rfl, if_pos rfl] at this
    exact Bool.noConfusion this

/-- The cylinder over the sphere with one stratum, its bulk labelled `b`. -/
def plainBordism (b : Bool) : twoPhases.DecoratedBordism (PlainSphere.sphere 1) (PlainSphere.sphere 1) :=
  { Bord.cylinder (PlainSphere.sphere 1) with
    admissible := PlainSphere.isAdmissible_cylinder
    decoration :=
      { bulk := fun _ => b
        surface := fun T => absurd T.2 fun ⟨x, hx, _⟩ =>
          PlainSphere.notMem_cylinder 1 (by omega) x hx
        line := fun T => absurd T.2 fun ⟨x, hx, _⟩ =>
          PlainSphere.notMem_cylinder 1 (by omega) x hx
        source_target := fun T => absurd T.2 fun ⟨x, hx, _⟩ =>
          PlainSphere.notMem_cylinder 1 (by omega) x hx
        fold_line := fun T => absurd T.2 fun ⟨x, hx, _⟩ =>
          PlainSphere.notMem_cylinder 1 (by omega) x hx } }

/-- Bordisms whose bulk labels alone differ are inequivalent and the identity is no morphism
between them. -/
theorem not_equiv_of_bulk_labels :
    ¬ (plainBordism true).Equiv (plainBordism false) ∧
      ¬ (plainBordism true).IsMorphism (plainBordism false) id := by
  have h3 : ∀ x, x ∈ (Bord.cylinder (PlainSphere.sphere 1)).strat.stratum 3 := fun x => by
    obtain ⟨j, hj⟩ := exists_mem_stratum (Bord.cylinder (PlainSphere.sphere 1)).strat x
    obtain rfl : j = 3 := by_contra fun h => PlainSphere.notMem_cylinder 1 h x hj
    exact hj
  refine ⟨fun ⟨h, _, ⟨hb, _, _⟩, _⟩ => ?_, fun ⟨_, hb, _, _⟩ => ?_⟩
  · let x : (Bord.cylinder (PlainSphere.sphere 1)).carrier := (∞, 0)
    have := hb ⟨_, mem_strataOfDim (h3 x)⟩ ⟨_, mem_strataOfDim (h3 (h x))⟩
      ⟨x, mem_connectedComponentIn (h3 x), mem_connectedComponentIn (h3 (h x))⟩
    simp [plainBordism] at this
  · let x : (Bord.cylinder (PlainSphere.sphere 1)).carrier := (∞, 0)
    have := hb ⟨_, mem_strataOfDim (h3 x)⟩ ⟨_, mem_strataOfDim (h3 x)⟩
      ⟨x, mem_connectedComponentIn (h3 x), mem_connectedComponentIn (h3 x)⟩
    simp [plainBordism] at this

/-- Equivalence of decorated bordisms is transitive. -/
theorem decoratedEquiv_trans {W W' W'' : D.DecoratedBordism M N} (hW : W.Equiv W')
    (hW' : W'.Equiv W'') : W.Equiv W'' := by
  obtain ⟨h, hh, ⟨a3, a2, a1⟩, δ, hδ, hin, hout⟩ := hW
  obtain ⟨k, hk, ⟨b3, b2, b1⟩, δ', hδ', hin', hout'⟩ := hW'
  have mid : ∀ j (T : W.strat.strataOfDim j) (x : W.carrier), x ∈ T.1 →
      ∃ U : W'.strat.strataOfDim j, h x ∈ U.1 := fun j T x hx => by
    have hj : h x ∈ W'.strat.stratum j := (Stratification.mem_stratum_iff (hh x).1.self_of_nhds j).2
      (subset_stratum_of_mem_strataOfDim T.2 hx)
    exact ⟨⟨_, mem_strataOfDim hj⟩, mem_connectedComponentIn hj⟩
  refine ⟨h.trans k, fun x => Stratification.IsIsoAt.comp (f := ⇑h) (g := ⇑k)
    h.continuous.continuousAt (hh x) (hk (h x)), ⟨?_, ?_, ?_⟩, min δ δ', lt_min hδ hδ',
    fun p hp => ?_, fun p hp => ?_⟩
  · rintro T T' ⟨x, hx, hx'⟩
    obtain ⟨U, hU⟩ := mid 3 T x hx
    exact (a3 T U ⟨x, hx, hU⟩).trans (b3 U T' ⟨h x, hU, hx'⟩)
  · rintro T T' ⟨x, hx, hx'⟩
    obtain ⟨U, hU⟩ := mid 2 T x hx
    exact (a2 T U ⟨x, hx, hU⟩).trans (b2 U T' ⟨h x, hU, hx'⟩)
  · rintro T T' ⟨x, hx, hx'⟩
    obtain ⟨U, hU⟩ := mid 1 T x hx
    exact (a1 T U ⟨x, hx, hU⟩).trans (b1 U T' ⟨h x, hU, hx'⟩)
  · rw [Homeomorph.trans_apply, hin p (hp.trans_le (min_le_left _ _)),
      hin' p (hp.trans_le (min_le_right _ _))]
  · rw [Homeomorph.trans_apply, hout p (hp.trans_le (min_le_left _ _)),
      hout' p (hp.trans_le (min_le_right _ _))]

/-- Morphisms of decorated bordisms compose. -/
theorem isMorphism_comp {M' N' M'' N'' : Closed.{0} 2} {W : D.DecoratedBordism M N}
    {W' : D.DecoratedBordism M' N'} {W'' : D.DecoratedBordism M'' N''} {f : W.carrier → W'.carrier}
    {f' : W'.carrier → W''.carrier} (hf : W.IsMorphism W' f) (hf' : W'.IsMorphism W'' f') :
    W.IsMorphism W'' (f' ∘ f) := by
  obtain ⟨⟨hc, hb, hs⟩, a3, a2, a1⟩ := hf
  obtain ⟨⟨hc', hb', hs'⟩, b3, b2, b1⟩ := hf'
  have mid : ∀ j (T : W.strat.strataOfDim j) (x : W.carrier), x ∈ T.1 →
      ∃ U : W'.strat.strataOfDim j, f x ∈ U.1 := fun j T x hx => by
    have hj : f x ∈ W'.strat.stratum j := (hs x j (subset_stratum_of_mem_strataOfDim T.2 hx)).1
    exact ⟨⟨_, mem_strataOfDim hj⟩, mem_connectedComponentIn hj⟩
  refine ⟨⟨hc'.comp hc, hb'.comp hb, fun x => IsSmoothMapAt.comp hc hb W.neat W'.neat hs (hs' (f x))⟩,
    ?_, ?_, ?_⟩
  · rintro T T' ⟨x, hx, hx'⟩
    obtain ⟨U, hU⟩ := mid 3 T x hx
    exact (a3 T U ⟨x, hx, hU⟩).trans (b3 U T' ⟨f x, hU, hx'⟩)
  · rintro T T' ⟨x, hx, hx'⟩
    obtain ⟨U, hU⟩ := mid 2 T x hx
    exact (a2 T U ⟨x, hx, hU⟩).trans (b2 U T' ⟨f x, hU, hx'⟩)
  · rintro T T' ⟨x, hx, hx'⟩
    obtain ⟨U, hU⟩ := mid 1 T x hx
    exact (a1 T U ⟨x, hx, hU⟩).trans (b1 U T' ⟨f x, hU, hx'⟩)

/-- No decorated bordism is the cylinder over the sphere whose stratum is oriented against the
surface: its bulk would be oriented against the manifold. -/
theorem decoratedBordism_ne_against :
    ∀ W : twoPhases.DecoratedBordism (PlainSphere.sphere (-1)) (PlainSphere.sphere (-1)),
      W.toBord ≠ Bord.cylinder (PlainSphere.sphere (-1)) := fun W h =>
  PlainSphere.not_isAdmissible_cylinder (h ▸ W.admissible)

/-- That sphere underlies no decorated surface, although it has all star disc charts. -/
theorem decoratedSurface_ne_against :
    ∀ A : twoPhases.DecoratedSurface, A.surface ≠ PlainSphere.sphere (-1) := fun A h =>
  PlainSphere.not_isAdmissible_cylinder (h ▸ A.admissible)

/-- For data with one label of each kind equivalence of decorated bordisms is equivalence of the
stratified bordisms. -/
theorem decoratedEquiv_iff_bordEquiv [Subsingleton D.D3] [Subsingleton D.D2] [Subsingleton D.D1]
    (W W' : D.DecoratedBordism M N) : W.Equiv W' ↔ W.toBord.Equiv W'.toBord :=
  ⟨bordEquiv_of_decoratedEquiv, fun ⟨h, hh, rest⟩ => ⟨h, hh,
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _,
      fun _ _ _ => Subsingleton.elim _ _⟩, rest⟩⟩

/-- A constant map onto a point of the boundary is a morphism. -/
theorem constant_isMorphism (b : Bool) :
    (plainBordism b).IsMorphism (plainBordism b)
      fun _ => ((∞, 0) : OnePoint ℂ × unitInterval) := by
  refine ⟨⟨continuous_const, fun _ _ => ?_, fun x j hx => ?_⟩, fun _ _ _ => rfl,
    fun T => absurd T.2 fun ⟨y, hy, _⟩ => PlainSphere.notMem_cylinder 1 (by omega) y hy,
    fun T => absurd T.2 fun ⟨y, hy, _⟩ => PlainSphere.notMem_cylinder 1 (by omega) y hy⟩
  · show ((∞, 0) : OnePoint ℂ × unitInterval) ∉ (Cylinder.strat (PlainSphere.sphere 1).toMfd).interior
    refine fun h => lt_irrefl (0 : ℝ) ?_
    exact ((Cylinder.mem_interior_iff (PlainSphere.sphere 1).toMfd _).1 h).1
  · obtain rfl : j = 3 := by_contra fun h => PlainSphere.notMem_cylinder 1 h x hx
    refine ⟨PlainSphere.mem_cylinder_three 1 _, fun c _ c' _ _ _ =>
      ⟨fun _ => (c' ⟨_, PlainSphere.mem_cylinder_three 1 _⟩).2, contDiffAt_const,
        Eventually.of_forall fun _ _ => rfl, ?_, fun k hk _ => ?_⟩⟩
    · rw [fderiv_const_apply, ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
      simp
    · obtain rfl : k = 2 := by omega
      rw [fderiv_const_apply]
      simp

/-- A constant map onto an interior point is no morphism: it moves the boundary. -/
theorem not_isMorphism_constant_interior (b : Bool) :
    ¬ (plainBordism b).IsMorphism (plainBordism b) fun _ => PlainSphere.middle 1 := by
  rintro ⟨⟨-, hb, -⟩, -⟩
  have h0 : ((∞, 0) : OnePoint ℂ × unitInterval) ∉
      (Cylinder.strat (PlainSphere.sphere 1).toMfd).interior := by
    refine fun h => lt_irrefl (0 : ℝ) ?_
    exact ((Cylinder.mem_interior_iff (PlainSphere.sphere 1).toMfd _).1 h).1
  exact hb h0 ((Stratification.mem_interior_iff_of_isOrientedIsoAt
    (Cylinder.isOrientedIsoAt_incl (PlainSphere.sphere 1).toMfd false
      (((0 : ℂ) : OnePoint ℂ), ⟨1, mem_Ici.2 zero_le_one⟩))).2
    ((Cylinder.mem_interior_piece (PlainSphere.sphere 1).toMfd false _).2 zero_lt_one))

/-- The flip of the interval keeps boundary and labels but is no morphism: it reverses the
orientation of the bulk. -/
theorem not_isMorphism_flip (b : Bool) :
    ¬ (plainBordism b).IsMorphism (plainBordism b) PlainSphere.flip := by
  rintro ⟨⟨-, -, hs⟩, -⟩
  let p₀ : ℂ × (Ici 0 : Set ℝ) := (0, ⟨1, mem_Ici.2 zero_le_one⟩)
  obtain ⟨hx, c, hc, hxc, hq⟩ := (PlainSphere.hasCoordinates_slab 1 p₀).transfer
    (PlainSphere.isOpenEmbedding_slabMap 1 false false) (PlainSphere.isOrientedIsoAt_slabMap 1 false false)
  obtain ⟨hx', c', hc', hxc', hq'⟩ := (rev_hasCoordinates
    (PlainSphere.hasCoordinates_slab 1 p₀)).transfer
    (PlainSphere.isOpenEmbedding_slabMap 1 true false) (PlainSphere.isOrientedIsoAt_slabMap 1 true false)
  obtain ⟨hfx, H⟩ := hs (PlainSphere.slabMap 1 false false p₀) 3 hx
  obtain ⟨g, -, hge, hdet, -⟩ := H c hc c' hc' hxc hxc'
  have hq0 := hq.self_of_nhds
  have hq0' := hq'.self_of_nhds
  have hflip : ∀ q, PlainSphere.flip (PlainSphere.slabMap 1 false false q) =
      PlainSphere.slabMap 1 true false q := fun q => rfl
  have hleft : ∀ i q, ((PlainSphere.isOpenEmbedding_slabMap 1 i false).toOpenPartialHomeomorph
      (PlainSphere.slabMap 1 i false)).symm (PlainSphere.slabMap 1 i false q) = q :=
    fun i q => IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ _
  have hcont : Continuous PlainSphere.flip := by
    unfold PlainSphere.flip
    fun_prop
  have hev : ∀ᶠ z in 𝓝 (PlainSphere.slabMap 1 false false p₀),
      g (coords (PlainSphere.middleChart 1) z) = coords (PlainSphere.middleChart 1) z := by
    have h1 := hge.and (hq.and ((continuous_subtype_val.continuousAt).eventually
      ((PlainSphere.isOpenEmbedding_slabMap 1 false false).isOpen_range.mem_nhds
        (mem_range_self p₀))))
    have h2 : ∀ᶠ y : (Bord.cylinder (PlainSphere.sphere 1)).strat.stratum 3 in
        𝓝 ⟨PlainSphere.slabMap 1 false false p₀, hx⟩, ∀ hy, ((c' ⟨PlainSphere.flip y.1, hy⟩).2 :
          Fin 3 → ℝ) = coords slabChart
            (((PlainSphere.isOpenEmbedding_slabMap 1 true false).toOpenPartialHomeomorph
              (PlainSphere.slabMap 1 true false)).symm (PlainSphere.flip y.1)) := by
      have hφ := PlainSphere.continuous_flipStratum
      filter_upwards [(hφ.tendsto ⟨PlainSphere.slabMap 1 false false p₀, hx⟩).eventually hq'] with
        y hy _
      exact hy.2
    have h3 := h1.and h2
    refine (eventually_nhds_stratum (hx := hx)).1 ?_ |>.mono fun z hz =>
      hz (PlainSphere.mem_cylinder_three 1 z)
    filter_upwards [h3] with y hy
    obtain ⟨⟨hg, ⟨-, hqy⟩, r, hr⟩, hy'⟩ := hy
    have e1 := hg (PlainSphere.mem_cylinder_three 1 _)
    erw [hqy, hy' (PlainSphere.mem_cylinder_three 1 _)] at e1
    erw [← hr, hflip, hleft, hleft] at e1
    rw [← hr]
    erw [PlainSphere.coords_middleChart]
    exact e1
  have hid : g =ᶠ[𝓝 (coords (PlainSphere.middleChart 1) (PlainSphere.middle 1))] id := by
    show ∀ᶠ v in 𝓝 _, g v = id v
    erw [← map_coords_of_pos (PlainSphere.isPositiveChart_middle 1).2.1
      (PlainSphere.coords_middle_pos 1), eventually_map]
    exact hev
  have hval : ((c ⟨_, hx⟩).2 : Fin 3 → ℝ) =
      coords (PlainSphere.middleChart 1) (PlainSphere.middle 1) := by
    refine hq0.2.trans ?_
    show coords slabChart _ = _
    exact ((congrArg (coords slabChart) (hleft false p₀)).trans
      (PlainSphere.coords_middleChart 1 p₀).symm)
  have hsgn : (c' ⟨PlainSphere.flip (PlainSphere.slabMap 1 false false p₀), hfx⟩).1 = -1 := hq0'.1
  erw [hval, hid.fderiv_eq, fderiv_id, hq0.1, hsgn] at hdet
  rw [ContinuousLinearMap.det] at hdet
  simp [SignedModel.sign] at hdet
  linarith

/-- The reflection of the sphere, followed by the collapse of the cylinder onto its first end. -/
def reflectToEnd (x : OnePoint ℂ × unitInterval) : OnePoint ℂ × unitInterval :=
  (OnePoint.map (starRingEnd ℂ) x.1, 0)

/-- The collapse onto an end through a reflection is no morphism, although its Jacobian vanishes
everywhere: on the boundary it reverses orientation, which clause (ii) of the source forbids. -/
theorem not_isMorphism_reflectToEnd (b : Bool) :
    ¬ (plainBordism b).IsMorphism (plainBordism b) reflectToEnd := by
  rintro ⟨⟨-, -, hs⟩, -⟩
  let p₀ : ℂ × (Ici 0 : Set ℝ) := (0, ⟨0, mem_Ici.2 le_rfl⟩)
  obtain ⟨hx, c, hc, hxc, hq⟩ := (PlainSphere.hasCoordinates_slab 1 p₀).transfer
    (PlainSphere.isOpenEmbedding_slabMap 1 false false) (PlainSphere.isOrientedIsoAt_slabMap 1 false false)
  let r₀ : ℂ × (Ici 0 : Set ℝ) → ℂ × (Ici 0 : Set ℝ) := fun q =>
    (starRingEnd ℂ q.1, ⟨0, mem_Ici.2 le_rfl⟩)
  have hr₀ : ∀ q, reflectToEnd (PlainSphere.slabMap 1 false false q) =
      PlainSphere.slabMap 1 false false (r₀ q) := fun q => by
    refine Prod.ext rfl (Subtype.ext ?_)
    show (0 : ℝ) = 1 - Real.exp (-(0 : ℝ))
    simp
  have hp₀ : reflectToEnd (PlainSphere.slabMap 1 false false p₀) =
      PlainSphere.slabMap 1 false false p₀ := by
    rw [hr₀]
    simp [r₀, p₀]
  have hleft : ∀ q, ((PlainSphere.isOpenEmbedding_slabMap 1 false false).toOpenPartialHomeomorph
      (PlainSphere.slabMap 1 false false)).symm (PlainSphere.slabMap 1 false false q) = q :=
    fun q => IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ _
  have hint : PlainSphere.slabMap 1 false false p₀ ∉
      (Bord.cylinder (PlainSphere.sphere 1)).strat.interior := fun h =>
    lt_irrefl (0 : ℝ) ((Cylinder.mem_interior_piece (PlainSphere.sphere 1).toMfd false _).1
      ((Stratification.mem_interior_iff_of_isOrientedIsoAt
        (Cylinder.isOrientedIsoAt_incl (PlainSphere.sphere 1).toMfd false
          (DefectSphere.incl false p₀.1, p₀.2))).1 h))
  obtain ⟨hfx, H⟩ := hs (PlainSphere.slabMap 1 false false p₀) 3 hx
  have hxc' : (⟨reflectToEnd (PlainSphere.slabMap 1 false false p₀), hfx⟩ :
      (Bord.cylinder (PlainSphere.sphere 1)).strat.stratum 3) ∈ c.source := by
    rw [show (⟨_, hfx⟩ : (Bord.cylinder (PlainSphere.sphere 1)).strat.stratum 3) = ⟨_, hx⟩ from
      Subtype.ext hp₀]
    exact hxc
  obtain ⟨g, hg, hge, -, hbd⟩ := H c hc c hc hxc hxc'
  have hdet := hbd 2 rfl hint
  have hrefl : Continuous reflectToEnd :=
    ((Complex.conjCLE.toHomeomorph.onePointCongr).continuous.comp continuous_fst).prodMk
      continuous_const
  let φ (y : (Bord.cylinder (PlainSphere.sphere 1)).strat.stratum 3) :
      (Bord.cylinder (PlainSphere.sphere 1)).strat.stratum 3 :=
    ⟨reflectToEnd y.1, PlainSphere.mem_cylinder_three 1 _⟩
  have hφc : Continuous φ := (hrefl.comp continuous_subtype_val).subtype_mk _
  have hφ0 : φ ⟨_, hx⟩ = ⟨_, hx⟩ := Subtype.ext hp₀
  have hφ : Tendsto φ (𝓝 ⟨_, hx⟩) (𝓝 ⟨_, hx⟩) := by
    have h := hφc.tendsto ⟨_, hx⟩
    rwa [hφ0] at h
  have hev : ∀ᶠ y : (Bord.cylinder (PlainSphere.sphere 1)).strat.stratum 3 in
      𝓝 ⟨_, hx⟩, ∀ r, PlainSphere.slabMap 1 false false r = y.1 →
        g (coords slabChart r) = coords slabChart (r₀ r) := by
    filter_upwards [hge, hq, hφ.eventually hq] with y hy hy₁ hy₂ r hr
    have e := hy (PlainSphere.mem_cylinder_three 1 _)
    erw [hy₁.2, hy₂.2] at e
    erw [← hr] at e
    erw [show (φ y).1 = PlainSphere.slabMap 1 false false (r₀ r) from
      (congrArg reflectToEnd hr.symm).trans (hr₀ r), hleft, hleft] at e
    exact e
  have hev' : ∀ᶠ r in 𝓝 p₀, g (coords slabChart r) = coords slabChart (r₀ r) := by
    have hc₀ : Tendsto (fun r => (⟨PlainSphere.slabMap 1 false false r,
        PlainSphere.mem_cylinder_three 1 _⟩ :
          (Bord.cylinder (PlainSphere.sphere 1)).strat.stratum 3)) (𝓝 p₀) (𝓝 ⟨_, hx⟩) :=
      ((PlainSphere.isOpenEmbedding_slabMap 1 false false).continuous.subtype_mk _).tendsto p₀
    filter_upwards [hc₀.eventually hev] with r hr using hr r rfl
  have hval : ((c ⟨_, hx⟩).2 : Fin 3 → ℝ) = coords slabChart p₀ :=
    hq.self_of_nhds.2.trans (congrArg (coords slabChart) (hleft p₀))
  erw [hval] at hg hdet
  have hd : HasFDerivAt g (fderiv ℝ g (coords slabChart p₀)) (coords slabChart p₀) :=
    (hg.differentiableAt (by simp)).hasFDerivAt
  -- the two tangential directions of the boundary
  have key : ∀ v : ℂ, fderiv ℝ g (coords slabChart p₀) ![v.re, v.im, 0] = ![v.re, -v.im, 0] := by
    intro v
    have h0 : coords slabChart p₀ + (0 : ℝ) • ![v.re, v.im, 0] = coords slabChart p₀ := by simp
    have hl : HasDerivAt (fun t : ℝ => g (coords slabChart p₀ + t • ![v.re, v.im, 0]))
        (fderiv ℝ g (coords slabChart p₀) ![v.re, v.im, 0]) 0 :=
      (by rw [h0]; exact hd : HasFDerivAt g (fderiv ℝ g (coords slabChart p₀))
        (coords slabChart p₀ + (0 : ℝ) • ![v.re, v.im, 0])).comp_hasDerivAt (0 : ℝ) (by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ![v.re, v.im, 0]).const_add
          (coords slabChart p₀))
    have hr : HasDerivAt (fun t : ℝ => t • ![v.re, -v.im, 0]) ![v.re, -v.im, 0] 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const ![v.re, -v.im, 0]
    refine hl.unique (hr.congr_of_eventuallyEq ?_)
    have hline : Tendsto (fun t : ℝ => ((t • v, ⟨0, mem_Ici.2 le_rfl⟩) : ℂ × (Ici 0 : Set ℝ)))
        (𝓝 0) (𝓝 p₀) := by
      refine (((continuous_id.smul continuous_const).prodMk continuous_const).tendsto 0).trans ?_
      simp [p₀]
    filter_upwards [hline.eventually hev'] with t ht
    rw [coords_slabChart, coords_slabChart] at ht
    convert ht using 1
    · congr 1
      rw [coords_slabChart]
      ext i
      fin_cases i <;> simp [p₀]
    · ext i
      fin_cases i <;> simp [r₀]
  have h1 := key 1
  have h2 := key Complex.I
  have hsign : ∀ y : (Bord.cylinder (PlainSphere.sphere 1)).strat.stratum 3,
      y.1 = PlainSphere.slabMap 1 false false p₀ → (c y).1 = 1 := fun y hy => by
    obtain rfl : y = ⟨_, hx⟩ := Subtype.ext hy
    exact hq.self_of_nhds.1
  erw [hsign _ rfl, hsign _ hp₀, Matrix.det_fin_two] at hdet
  simp only [Matrix.submatrix_apply, LinearMap.toMatrix'_apply] at hdet
  have f0 : (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) = ![(1 : ℂ).re, (1 : ℂ).im, 0] := by
    ext i; fin_cases i <;> simp
  have f1 : (Pi.single (1 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) = ![Complex.I.re, Complex.I.im, 0] := by
    ext i; fin_cases i <;> simp
  simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, neg_zero] at h1 h2
  simp [SignedModel.sign, f0, f1, h1, h2] at hdet
  linarith

/-- A constant map onto a boundary point is a morphism of stratified bordisms; the collapse onto an
interior point, the flip of the interval and the collapse onto an end through a reflection are
none. -/
theorem isMorphism_strat_plain :
    let S := (Bord.cylinder (PlainSphere.sphere 1)).strat
    S.IsMorphism S (fun _ => ((∞, 0) : OnePoint ℂ × unitInterval)) ∧
      ¬ S.IsMorphism S (fun _ => PlainSphere.middle 1) ∧
      ¬ S.IsMorphism S PlainSphere.flip ∧ ¬ S.IsMorphism S reflectToEnd :=
  ⟨(constant_isMorphism true).1,
    fun h => not_isMorphism_constant_interior true ⟨h, fun _ _ _ => rfl,
      fun T => absurd T.2 fun ⟨y, hy, _⟩ => PlainSphere.notMem_cylinder 1 (by omega) y hy,
      fun T => absurd T.2 fun ⟨y, hy, _⟩ => PlainSphere.notMem_cylinder 1 (by omega) y hy⟩,
    fun h => not_isMorphism_flip true ⟨h, fun _ _ _ => rfl,
      fun T => absurd T.2 fun ⟨y, hy, _⟩ => PlainSphere.notMem_cylinder 1 (by omega) y hy,
      fun T => absurd T.2 fun ⟨y, hy, _⟩ => PlainSphere.notMem_cylinder 1 (by omega) y hy⟩,
    fun h => not_isMorphism_reflectToEnd true ⟨h, fun _ _ _ => rfl,
      fun T => absurd T.2 fun ⟨y, hy, _⟩ => PlainSphere.notMem_cylinder 1 (by omega) y hy,
      fun T => absurd T.2 fun ⟨y, hy, _⟩ => PlainSphere.notMem_cylinder 1 (by omega) y hy⟩⟩

end OrientedStratified.Sanity

end
