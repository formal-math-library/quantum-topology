import Canon.Lemmas.CobordismLow.CW.Puncture

/-!
# Induction over finite subcomplexes

Let a principal bundle lie over a CW complex and let `Q` be a property of subsets.  Assume that
`Q` holds for the empty set and for contractible sets with a section, that it glues along two
open sets and that it passes along equivariant deformations.  Then it holds for every finite
subcomplex.  A cell of greatest dimension is removed: the punctured subcomplex deforms onto the
smaller one, the open cell is convex, and the punctured open cell is a union of finitely many
convex open pieces, so no sphere is needed.

## Main results

* `CobordismLow.cellUnion_induction`: the induction.
-/

open Set Metric Topology Topology.RelCWComplex unitInterval

namespace CobordismLow

section Convex

variable {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C] {n : ℕ} {i : cell C n}

/-- The image of an open subset of the open ball is cut out of the open cell by an open set. -/
theorem exists_open_map_image_eq {W : Set (Fin n → ℝ)} (hW : IsOpen W) (hWb : W ⊆ ball 0 1) :
    ∃ O : Set X, IsOpen O ∧ openCell n i ∩ O = map n i '' W := by
  have htarget : openCell n i = (map n i).target := by
    rw [openCell, ← source_eq n i, (map n i).image_source_eq_target]
  obtain ⟨O, hO, hOW⟩ := continuousOn_iff'.1 (continuousOn_symm n i) W hW
  refine ⟨O, hO, ?_⟩
  rw [htarget, inter_comm, ← hOW, inter_comm,
    ← (map n i).image_eq_target_inter_inv_preimage (by rwa [source_eq])]

/-- The inverse of a cell on the image of a subset of the open ball. -/
theorem map_symm_mem_and_eq {W : Set (Fin n → ℝ)} (hWb : W ⊆ ball 0 1) {x : X}
    (hx : x ∈ map n i '' W) :
    (map n i).symm x ∈ W ∧ map n i ((map n i).symm x) = x ∧ x ∈ (map n i).target := by
  obtain ⟨w, hw, rfl⟩ := hx
  have hs : w ∈ (map n i).source := (source_eq n i).symm ▸ hWb hw
  rw [(map n i).left_inv hs]
  exact ⟨hw, rfl, (map n i).map_source hs⟩

/-- The image of a subset of the open ball as a space is the subset. -/
noncomputable def cellImageHomeomorph {W : Set (Fin n → ℝ)} (hWb : W ⊆ ball 0 1) :
    W ≃ₜ (map n i '' W : Set X) where
  toFun w := ⟨map n i w, mem_image_of_mem _ w.2⟩
  invFun x := ⟨(map n i).symm x, (map_symm_mem_and_eq hWb x.2).1⟩
  left_inv w := Subtype.ext ((map n i).left_inv ((source_eq n i).symm ▸ hWb w.2))
  right_inv x := Subtype.ext (map_symm_mem_and_eq hWb x.2).2.1
  continuous_toFun := Continuous.subtype_mk ((continuousOn n i).comp_continuous
    continuous_subtype_val fun w => ball_subset_closedBall (hWb w.2)) _
  continuous_invFun := Continuous.subtype_mk ((continuousOn_symm n i).comp_continuous
    continuous_subtype_val fun x => (map_symm_mem_and_eq hWb x.2).2.2) _

variable {G P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace P] [MulAction G P]
  {π : P → X}

/-- A nonempty convex open piece of an open cell is contractible and a principal bundle has a
section over it. -/
theorem contractibleSpace_and_exists_section (h : IsPrincipalBundle G π) {W : Set (Fin n → ℝ)}
    (hWb : W ⊆ ball 0 1) (hne : W.Nonempty) (hconv : Convex ℝ W) :
    ContractibleSpace (map n i '' W : Set X) ∧
      ∃ s : (map n i '' W : Set X) → P, Continuous s ∧ ∀ x, π (s x) = x := by
  have := hconv.contractibleSpace hne
  refine ⟨(cellImageHomeomorph hWb).toHomotopyEquiv.contractibleSpace_iff.1 this, ?_⟩
  obtain ⟨L, hL, hLπ⟩ := exists_lift_closedBall h (continuousOn n i)
  refine ⟨fun x => L ⟨((cellImageHomeomorph hWb).symm x).1,
    ball_subset_closedBall (hWb ((cellImageHomeomorph hWb).symm x).2)⟩,
    hL.comp (Continuous.subtype_mk
      (continuous_subtype_val.comp (cellImageHomeomorph hWb).symm.continuous) _),
    fun x => (hLπ _).trans ?_⟩
  exact congrArg Subtype.val ((cellImageHomeomorph hWb).apply_symm_apply x)

end Convex

variable {G P X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace P] [TopologicalSpace X] [T2Space X] [MulAction G P] {π : P → X}
  {C : Set X} [CWComplex C] {Q : Set X → Prop}

omit [IsTopologicalGroup G] [T2Space X] in
/-- The property holds at a union of finitely many convex open pieces of an open cell. -/
theorem property_convexUnion (h : IsPrincipalBundle G π) (hempty : Q ∅)
    (hcontr : ∀ T : Set X, ContractibleSpace T →
      (∃ s : T → P, Continuous s ∧ ∀ x, π (s x) = x) → Q T)
    (hglue : ∀ T U V : Set X, IsOpen U → IsOpen V → T ⊆ U ∪ V →
      Q (T ∩ U) → Q (T ∩ V) → Q (T ∩ (U ∩ V)) → Q T)
    {n : ℕ} {i : cell C n} (l : List (Set (Fin n → ℝ)))
    (hl : ∀ W ∈ l, IsOpen W ∧ Convex ℝ W ∧ W ⊆ ball 0 1) :
    Q (map n i '' {y | ∃ W ∈ l, y ∈ W}) := by
  suffices ∀ k, ∀ l : List (Set (Fin n → ℝ)), l.length = k →
      (∀ W ∈ l, IsOpen W ∧ Convex ℝ W ∧ W ⊆ ball 0 1) →
      Q (map n i '' {y | ∃ W ∈ l, y ∈ W}) from this _ l rfl hl
  intro k
  induction k with
  | zero =>
    intro l hk _
    obtain rfl := List.length_eq_zero_iff.1 hk
    simpa using hempty
  | succ k ih =>
    intro l hk hl
    obtain ⟨W, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hk
    obtain ⟨hWo, hWc, hWb⟩ := hl W List.mem_cons_self
    have hl' : ∀ W' ∈ l, IsOpen W' ∧ Convex ℝ W' ∧ W' ⊆ ball 0 1 := fun W' hW' =>
      hl W' (List.mem_cons_of_mem _ hW')
    set R : Set (Fin n → ℝ) := {y | ∃ W' ∈ l, y ∈ W'} with hR
    have hRb : R ⊆ ball 0 1 := fun y ⟨W', hW', hy⟩ => (hl' W' hW').2.2 hy
    have hRo : IsOpen R := by
      rw [show R = ⋃ W' ∈ {W' | W' ∈ l}, W' by ext; simp [R]]
      exact isOpen_biUnion fun W' hW' => (hl' W' hW').1
    have hcons : {y : Fin n → ℝ | ∃ W' ∈ W :: l, y ∈ W'} = W ∪ R := by ext; simp [R]
    rw [hcons]
    obtain ⟨U, hU, hUW⟩ := exists_open_map_image_eq (i := i) hWo hWb
    obtain ⟨V, hV, hVR⟩ := exists_open_map_image_eq (i := i) hRo hRb
    have hsub : ∀ {O : Set X} {Z : Set (Fin n → ℝ)}, openCell n i ∩ O = map n i '' Z →
        Z ⊆ W ∪ R → map n i '' (W ∪ R) ∩ O = map n i '' Z := by
      intro O Z hOZ hZ
      refine Subset.antisymm (fun x ⟨hx, hxO⟩ => hOZ ▸ ⟨image_mono
        (union_subset hWb hRb) hx, hxO⟩) (fun x hx => ⟨image_mono hZ hx, ?_⟩)
      exact (hOZ.symm ▸ hx : x ∈ openCell n i ∩ O).2
    have hUT := hsub hUW subset_union_left
    have hVT := hsub hVR subset_union_right
    refine hglue _ U V hU hV ?_ ?_ ?_ ?_
    · rw [image_union]
      exact union_subset_union ((hUW.symm.trans_subset inter_subset_right))
        (hVR.symm.trans_subset inter_subset_right)
    · rw [hUT]
      rcases W.eq_empty_or_nonempty with rfl | hne
      · rw [image_empty]
        exact hempty
      · obtain ⟨h₁, h₂⟩ := contractibleSpace_and_exists_section (i := i) h hWb hne hWc
        exact hcontr _ h₁ h₂
    · rw [hVT]
      exact ih l (by simpa using hk) hl'
    · have : map n i '' (W ∪ R) ∩ (U ∩ V) = map n i '' (W ∩ R) := by
        have hinj : InjOn (map n i) (W ∪ R) := fun a ha b hb hab =>
          (map n i).injOn (by rw [source_eq]; exact union_subset hWb hRb ha)
            (by rw [source_eq]; exact union_subset hWb hRb hb) hab
        rw [inter_inter_distrib_left, hUT, hVT,
          hinj.image_inter subset_union_left subset_union_right]
      rw [this, show W ∩ R = {y | ∃ W' ∈ l.map (W ∩ ·), y ∈ W'} by
        ext; simp [R, exists_and_left, and_left_comm]]
      exact ih _ (by simpa using hk) fun W' hW' => by
        obtain ⟨W'', hW'', rfl⟩ := List.mem_map.1 hW'
        exact ⟨hWo.inter (hl' W'' hW'').1, hWc.inter (hl' W'' hW'').2.1,
          inter_subset_left.trans hWb⟩

omit [IsTopologicalGroup G] [T2Space X] in
/-- The property holds at an open cell without its centre. -/
theorem property_puncturedCell (h : IsPrincipalBundle G π) (hempty : Q ∅)
    (hcontr : ∀ T : Set X, ContractibleSpace T →
      (∃ s : T → P, Continuous s ∧ ∀ x, π (s x) = x) → Q T)
    (hglue : ∀ T U V : Set X, IsOpen U → IsOpen V → T ⊆ U ∪ V →
      Q (T ∩ U) → Q (T ∩ V) → Q (T ∩ (U ∩ V)) → Q T) (n : ℕ) (i : cell C n) :
    Q (map n i '' (ball 0 1 \ {0})) := by
  let l : List (Set (Fin n → ℝ)) := (List.finRange n).flatMap fun j =>
    [ball 0 1 ∩ {y | 0 < y j}, ball 0 1 ∩ {y | y j < 0}]
  have hl : {y : Fin n → ℝ | ∃ W ∈ l, y ∈ W} = ball 0 1 \ {0} := by
    ext y
    simp only [l, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false, mem_ofPred_eq, mem_sdiff, mem_singleton_iff]
    constructor
    · rintro ⟨W, ⟨j, rfl | rfl⟩, hy, hj⟩ <;> exact ⟨hy, fun h0 => by simp [h0] at hj⟩
    · rintro ⟨hy, h0⟩
      obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
      rcases lt_or_gt_of_ne hj with hj | hj
      exacts [⟨_, ⟨j, Or.inr rfl⟩, hy, hj⟩, ⟨_, ⟨j, Or.inl rfl⟩, hy, hj⟩]
  rw [← hl]
  refine property_convexUnion h hempty hcontr hglue l fun W hW => ?_
  simp only [l, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false] at hW
  obtain ⟨j, rfl | rfl⟩ := hW
  · exact ⟨isOpen_ball.inter (isOpen_lt continuous_const (continuous_apply j)),
      (convex_ball (0 : Fin n → ℝ) 1).inter (convex_halfSpace_gt (LinearMap.proj
        (R := ℝ) (φ := fun _ : Fin n => ℝ) j).isLinear 0), inter_subset_left⟩
  · exact ⟨isOpen_ball.inter (isOpen_lt (continuous_apply j) continuous_const),
      (convex_ball (0 : Fin n → ℝ) 1).inter (convex_halfSpace_lt (LinearMap.proj
        (R := ℝ) (φ := fun _ : Fin n => ℝ) j).isLinear 0), inter_subset_left⟩

/-- **Induction over finite subcomplexes.** A property of subsets of the base of a principal
bundle that holds for the empty set and for contractible sets with a section, glues along two
open sets and passes along equivariant deformations holds for every finite subcomplex. -/
theorem cellUnion_induction (h : IsPrincipalBundle G π) (hempty : Q ∅)
    (hcontr : ∀ T : Set X, ContractibleSpace T →
      (∃ s : T → P, Continuous s ∧ ∀ x, π (s x) = x) → Q T)
    (hglue : ∀ T U V : Set X, IsOpen U → IsOpen V → T ⊆ U ∪ V →
      Q (T ∩ U) → Q (T ∩ V) → Q (T ∩ (U ∩ V)) → Q T)
    (hdeform : ∀ A V : Set X, A ⊆ V →
      ∀ L : I × {p : P // π p ∈ V} → P, Continuous L →
        (∀ t (g : G) (p : P) (hp : π p ∈ V) (hgp : π (g • p) ∈ V),
          L (t, ⟨g • p, hgp⟩) = g • L (t, ⟨p, hp⟩)) →
        (∀ q, π (L q) ∈ V) → (∀ p, L (0, p) = p.1) → (∀ p, π (L (1, p)) ∈ A) →
        (∀ q, π q.2.1 ∈ A → π (L q) ∈ A) → Q A → Q V)
    {S : Finset (Σ n, cell C n)} (hS : IsClosedCells S) : Q (cellUnion S) := by
  classical
  suffices ∀ k, ∀ S : Finset (Σ n, cell C n), S.card = k → IsClosedCells S → Q (cellUnion S)
    from this _ S rfl hS
  intro k
  induction k with
  | zero =>
    intro S hk _
    obtain rfl := Finset.card_eq_zero.1 hk
    simpa [cellUnion] using hempty
  | succ k ih =>
    intro S hk hS
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨e, he, htop⟩ := S.exists_max_image (fun f => f.1) hne
    have hA := ih (S.erase e) (by rw [Finset.card_erase_of_mem he]; omega) (hS.erase htop)
    obtain ⟨n, i⟩ := e
    set c : X := map n i 0
    obtain ⟨L, hLc, hLeq, hLV, hL0, hL1, hLA⟩ :=
      exists_puncture_deformation (e := ⟨n, i⟩) h hS he htop
    have hc : c ∈ openCell n i := map_zero_mem_openCell n i
    have hcA : c ∉ cellUnion (S.erase ⟨n, i⟩) := notMem_cellUnion_erase (e := ⟨n, i⟩) hc
    have hV : Q (cellUnion S \ {c}) :=
      hdeform _ _ (fun x hx => ⟨cellUnion_mono (Finset.erase_subset _ _) hx,
        fun hxc => hcA (hxc ▸ hx)⟩) L hLc hLeq hLV hL0 hL1 hLA hA
    have hunion := cellUnion_eq_union_erase he
    have hopen : cellUnion S ∩ (cellUnion (S.erase ⟨n, i⟩))ᶜ = openCell n i := by
      rw [hunion, union_inter_distrib_right, inter_compl_self, empty_union]
      exact inter_eq_left.2 fun x hx => notMem_cellUnion_erase (e := ⟨n, i⟩) hx
    refine hglue _ (cellUnion (S.erase ⟨n, i⟩))ᶜ {c}ᶜ
      (hS.erase htop).isCompact.isClosed.isOpen_compl isClosed_singleton.isOpen_compl ?_ ?_ hV ?_
    · intro x _
      by_cases hxc : x = c
      · exact Or.inl (hxc ▸ hcA)
      · exact Or.inr hxc
    · rw [hopen]
      obtain ⟨h₁, h₂⟩ := contractibleSpace_and_exists_section (i := i) h subset_rfl
        ⟨0, mem_ball_self one_pos⟩ (convex_ball (0 : Fin n → ℝ) 1)
      exact hcontr _ h₁ h₂
    · rw [← inter_assoc, hopen]
      have himage : openCell n i ∩ {c}ᶜ = map n i '' (ball 0 1 \ {0}) := by
        have hinj : InjOn (map n i) (ball 0 1) := by
          rw [← source_eq n i]
          exact (map n i).injOn
        rw [hinj.image_sdiff_subset (singleton_subset_iff.2 (mem_ball_self one_pos)),
          image_singleton]
        rfl
      rw [himage]
      exact property_puncturedCell h hempty hcontr hglue n i

end CobordismLow
