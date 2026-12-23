import Canon.Bridge.Proofs.CraneYetter.Moves.Transport

/-!
# Exchanging the faces of a 5-simplex in a family

When a family is changed only in the faces of one 5-simplex, its sum changes only in a local
factor: the sum over the labels and indices of the faces interior to the exchanged part. If the
local factors agree up to the power of the dimension counting interior vertices and edges, the
sums agree.

## Main definitions

* `CraneYetter.Bridge.Facets.Exchange`: families that differ in the faces of one 5-simplex.
* `CraneYetter.Bridge.localFaces`, `CraneYetter.Bridge.localSum`: the interior faces and the
  local factor.

## Main results

* `CraneYetter.Bridge.Facets.CanMove.exchange`: a move is an exchange.
* `CraneYetter.Bridge.facetSum_eq_of_exchange`: equal local factors give equal sums.
-/

open CategoryTheory MonoidalCategory Canon Canon.StateSum Module

namespace CraneYetter.Bridge

universe w v u t i

variable {V : Type t}

namespace Facets

/-- The families `P` and `Q` differ in the faces of the 5-simplex `w`: those opposite to the
positions outside `S`, with signs `σ`, are in `P` and those opposite to `S`, with signs `σ'`, are
in `Q`. The two parts are the only simplices through their interior faces. -/
structure Exchange [DecidableEq V] (P Q : Finset (Fin 5 → V)) (w : Fin 6 → V) (S : Finset (Fin 6))
    (σ σ' : Fin 6 → ℤˣ) : Prop where
  /-- The six vertices are distinct. -/
  injective : Function.Injective w
  /-- Some position is in `S`. -/
  nonempty : S.Nonempty
  /-- Some position is outside `S`. -/
  nonempty_compl : Sᶜ.Nonempty
  /-- The first part. -/
  left_subset : side w Sᶜ σ ⊆ P
  /-- The second part. -/
  right_subset : side w S σ' ⊆ Q
  /-- Outside the two parts the families agree. -/
  sdiff_eq : P \ side w Sᶜ σ = Q \ side w S σ'
  /-- A simplex of `P` through the vertices at `S` is in the first part. -/
  mem_left : ∀ t ∈ P, (∀ i ∈ S, w i ∈ Set.range t) → t ∈ side w Sᶜ σ
  /-- A simplex of `Q` through the other vertices is in the second part. -/
  mem_right : ∀ t ∈ Q, (∀ i ∈ Sᶜ, w i ∈ Set.range t) → t ∈ side w S σ'

variable [DecidableEq V] {P Q : Finset (Fin 5 → V)} {w : Fin 6 → V} {S : Finset (Fin 6)}
  {σ σ' : Fin 6 → ℤˣ}

/-- The faces on one side. -/
theorem mem_side {t : Fin 5 → V} :
    t ∈ side w S σ ↔ ∃ i ∈ S, ∃ e : Equiv.Perm (Fin 5),
      Equiv.Perm.sign e = σ i ∧ w ∘ i.succAbove ∘ e = t := by
  simp [side]

/-- The vertices of a face on a side. -/
theorem range_of_mem_side {t : Fin 5 → V} (h : t ∈ side w S σ) :
    ∃ i ∈ S, Set.range t = w '' {i}ᶜ := by
  obtain ⟨i, hi, e, -, rfl⟩ := mem_side.1 h
  exact ⟨i, hi, by rw [Set.range_comp, e.surjective.range_comp, Fin.range_succAbove]⟩

/-- A face on a side misses the vertex opposite to it. -/
theorem exists_notMem_range (hw : Function.Injective w) {t : Fin 5 → V} (h : t ∈ side w S σ) :
    ∃ i ∈ S, w i ∉ Set.range t := by
  obtain ⟨i, hi, hr⟩ := range_of_mem_side h
  exact ⟨i, hi, hr ▸ fun ⟨l, hl, he⟩ => hl (hw he)⟩

/-- An exchange backwards is one. -/
theorem Exchange.symm (h : Exchange P Q w S σ σ') : Exchange Q P w Sᶜ σ' σ where
  injective := h.injective
  nonempty := h.nonempty_compl
  nonempty_compl := by simpa using h.nonempty
  left_subset := by simpa using h.right_subset
  right_subset := h.left_subset
  sdiff_eq := by simpa using h.sdiff_eq.symm
  mem_left := by simpa using h.mem_right
  mem_right := by simpa using h.mem_left

/-- A move is an exchange. -/
theorem CanMove.exchange (h : CanMove P w S) :
    Exchange P (move P w S) w S (fun i => (-1) ^ ((i : ℕ) + 1)) fun i => (-1) ^ (i : ℕ) := by
  have hout : ∀ t ∈ newSide w S, t ∉ P := fun t ht htP => by
    obtain ⟨i, hi, hr⟩ := range_of_mem_side ht
    obtain ⟨b, hb, hbt⟩ := h.not_mem_range t htP
    rw [hr] at hbt
    exact hbt ⟨b, fun e : b = i => Finset.mem_compl.1 hb (e ▸ hi), rfl⟩
  refine ⟨h.injective, h.nonempty, h.nonempty_compl, h.oldSide_subset,
    fun t ht => Finset.mem_union_right _ ht, ?_, h.mem_oldSide, fun t ht hS => ?_⟩
  · ext t
    simp only [move, Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨h1, h2⟩ => ⟨Or.inl ⟨h1, h2⟩, fun h3 => hout t h3 h1⟩,
      fun ⟨h1, h2⟩ => h1.resolve_right h2⟩
  · refine (Finset.mem_union.1 ht).resolve_left fun hm => ?_
    obtain ⟨b, hb, hbt⟩ := h.not_mem_range t (Finset.mem_sdiff.1 hm).1
    exact hbt (hS b hb)

end Facets

/-- The faces interior to the simplices of `w` opposite to the positions outside `S`. -/
def localFaces [DecidableEq V] (w : Fin 6 → V) (S : Finset (Fin 6)) (m : ℕ) :
    Finset (Fin m → V) :=
  ((Finset.univ : Finset (Fin m → Fin 6)).filter fun u =>
    StrictMono u ∧ S ⊆ Finset.univ.image u ∧ ¬ Sᶜ ⊆ Finset.univ.image u).image (w ∘ ·)

section Faces

variable [LinearOrder V] {P Q : Finset (Fin 5 → V)} {w : Fin 6 → V} {S : Finset (Fin 6)}
  {σ σ' : Fin 6 → ℤˣ}

/-- An increasing tuple within the six vertices comes from increasing positions. -/
theorem exists_positions (hw : StrictMono w) {m : ℕ} {q : Fin m → V} (hq : StrictMono q)
    {A : Set (Fin 6)} (h : Set.range q ⊆ w '' A) :
    ∃ u : Fin m → Fin 6, StrictMono u ∧ w ∘ u = q ∧ ∀ a, u a ∈ A := by
  choose u hu hwu using fun a => h ⟨a, rfl⟩
  exact ⟨u, fun a b hab => hw.lt_iff_lt.1 (by rw [hwu, hwu]; exact hq hab), funext hwu, hu⟩

omit [LinearOrder V] in
/-- A tuple of vertices of the six contains the vertex at a position if it has that position. -/
theorem mem_range_comp_iff (hw : Function.Injective w) {m : ℕ} {u : Fin m → Fin 6} {i : Fin 6} :
    w i ∈ Set.range (w ∘ u) ↔ i ∈ Finset.univ.image u := by
  simp [hw.eq_iff]

variable (h : Facets.Exchange P Q w S σ σ') (hw : StrictMono w)

include h hw

/-- A simplex through all the vertices at `S` is local. -/
theorem mem_localFaces_five {s : Fin 5 → V} (hs : s ∈ Facets.faces P 5)
    (hS : ∀ i ∈ S, w i ∈ Set.range s) : s ∈ localFaces w S 5 := by
  obtain ⟨hsm, e, he⟩ := Facets.mem_faces_five.1 hs
  obtain ⟨b, hb, hr⟩ := Facets.range_of_mem_side
    (h.mem_left _ he (by simpa [Set.range_comp, e.surjective.range_eq] using hS))
  rw [e.surjective.range_comp] at hr
  obtain ⟨u, hu, rfl, hub⟩ := exists_positions hw hsm hr.subset
  refine Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu,
    fun i hi => (mem_range_comp_iff hw.injective).1 (hS i hi), fun hc => ?_⟩, rfl⟩
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (hc hb)
  exact hub a ha

/-- The local faces are faces. -/
theorem localFaces_subset (m : ℕ) : localFaces w S m ⊆ Facets.faces P m := by
  intro q hq
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hq
  obtain ⟨hum, -, hc⟩ := (Finset.mem_filter.1 hu).2
  obtain ⟨b, hb, hbu⟩ := Finset.not_subset.1 hc
  obtain ⟨e, he⟩ : ∃ e : Equiv.Perm (Fin 5), Equiv.Perm.sign e = σ b := by
    rcases Int.units_eq_one_or (σ b) with hs | hs
    · exact ⟨1, by simp [hs]⟩
    · exact ⟨Equiv.swap 0 1, by simp [hs]⟩
  have hside := h.left_subset (Facets.mem_side.2 ⟨b, hb, e, he, rfl⟩)
  choose v hv using fun a => Fin.exists_succAbove_eq
    (show u a ≠ b from fun e => hbu (e ▸ Finset.mem_image_of_mem u (Finset.mem_univ a)))
  exact Facets.mem_faces.2 ⟨hw.comp hum, _, hside, e.symm ∘ v, funext fun a => by simp [hv a]⟩

/-- A face of the first family that is not local is a face of the second that is not local. -/
theorem mem_faces_sdiff {m : ℕ} {q : Fin m → V}
    (hq : q ∈ Facets.faces P m \ localFaces w S m) :
    q ∈ Facets.faces Q m \ localFaces w Sᶜ m := by
  obtain ⟨hqf, hloc⟩ := Finset.mem_sdiff.1 hq
  obtain ⟨hqm, t, ht, v, rfl⟩ := Facets.mem_faces.1 hqf
  by_cases hside : t ∈ Facets.side w Sᶜ σ
  · obtain ⟨b, hb, hr⟩ := Facets.range_of_mem_side hside
    obtain ⟨u, hu, hwu, hub⟩ := exists_positions hw hqm
      ((Set.range_comp_subset_range v t).trans hr.subset)
    have hbu : b ∉ Finset.univ.image u := fun hc => by
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hc
      exact hub a ha
    have hSu : ¬ S ⊆ Finset.univ.image u := fun hc => hloc (Finset.mem_image.2
      ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu, hc, fun hd => hbu (hd hb)⟩, hwu⟩)
    obtain ⟨i, hi, hiu⟩ := Finset.not_subset.1 hSu
    refine Finset.mem_sdiff.2 ⟨?_, fun hc => ?_⟩
    · obtain ⟨e, he⟩ : ∃ e : Equiv.Perm (Fin 5), Equiv.Perm.sign e = σ' i := by
        rcases Int.units_eq_one_or (σ' i) with hs | hs
        · exact ⟨1, by simp [hs]⟩
        · exact ⟨Equiv.swap 0 1, by simp [hs]⟩
      choose v' hv' using fun a => Fin.exists_succAbove_eq
        (show u a ≠ i from fun e => hiu (e ▸ Finset.mem_image_of_mem u (Finset.mem_univ a)))
      exact Facets.mem_faces.2 ⟨hqm, _, h.right_subset (Facets.mem_side.2 ⟨i, hi, e, he, rfl⟩),
        e.symm ∘ v', funext fun a => by simpa [hv' a] using congrFun hwu a⟩
    · obtain ⟨u', hu', hwu'⟩ := Finset.mem_image.1 hc
      have : u' = u := funext fun a => hw.injective (congrFun (hwu'.trans hwu.symm) a)
      exact hbu (this ▸ (Finset.mem_filter.1 hu').2.2.1 hb)
  · have htQ := Finset.mem_sdiff.1 (h.sdiff_eq ▸ Finset.mem_sdiff.2 ⟨ht, hside⟩)
    refine Finset.mem_sdiff.2 ⟨Facets.mem_faces.2 ⟨hqm, t, htQ.1, v, rfl⟩, fun hc => ?_⟩
    obtain ⟨u, hu, hwu⟩ := Finset.mem_image.1 hc
    refine htQ.2 (h.mem_right t htQ.1 fun i hi => ?_)
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 ((Finset.mem_filter.1 hu).2.2.1 hi)
    exact ⟨v a, (congrFun hwu a).symm.trans (congrArg w ha)⟩

/-- Outside the local faces the families have the same faces. -/
theorem faces_sdiff_eq (m : ℕ) :
    Facets.faces P m \ localFaces w S m = Facets.faces Q m \ localFaces w Sᶜ m := by
  refine Finset.Subset.antisymm (fun q hq => mem_faces_sdiff h hw hq) fun q hq => ?_
  simpa using mem_faces_sdiff h.symm hw hq

/-- A simplex of the first family that is not local belongs to the second. -/
theorem mem_of_notMem_localFaces {s : Fin 5 → V} (hs : s ∈ Facets.faces P 5)
    (hloc : s ∉ localFaces w S 5) (hsP : s ∈ P) : s ∈ Q := by
  refine (Finset.mem_sdiff.1 (h.sdiff_eq ▸ Finset.mem_sdiff.2 ⟨hsP, fun hside => ?_⟩)).1
  refine hloc (mem_localFaces_five h hw hs fun i hi => ?_)
  obtain ⟨b, hb, hr⟩ := Facets.range_of_mem_side hside
  rw [hr]
  exact ⟨i, fun e : i = b => Finset.mem_compl.1 hb (e ▸ hi), rfl⟩

omit h hw in
/-- The local simplices. -/
theorem localFaces_five : localFaces w S 5 = Sᶜ.image fun b => w ∘ b.succAbove := by
  ext q
  simp only [localFaces, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, ⟨hu, -, hc⟩, rfl⟩
    obtain ⟨b, hb, hbu⟩ := Finset.not_subset.1 hc
    refine ⟨b, hb, congrArg (w ∘ ·) (Facets.eq_of_range_eq (Fin.strictMono_succAbove b) hu ?_)⟩
    rw [Fin.range_succAbove]
    refine (Set.eq_of_subset_of_ncard_le (fun a ha => ?_) ?_).symm
    · rintro (rfl : a = b)
      exact hbu (by simpa using ha)
    · rw [Set.ncard_range_of_injective hu.injective, Set.ncard_compl]
      simp
  · rintro ⟨b, hb, rfl⟩
    refine ⟨b.succAbove, ⟨Fin.strictMono_succAbove b, fun i hi => ?_, fun hc => ?_⟩, rfl⟩
    · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq
        (show i ≠ b from fun e => Finset.mem_compl.1 hb (e ▸ hi))
      exact Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩
    · obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (hc hb)
      exact Fin.succAbove_ne b a ha

end Faces

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C] {ι : Type i}
  [Fintype ι] {J : ι → C}

variable (k J) in
/-- The sum over the labels and indices of the interior faces of one side of an exchange of the
product of the factors of that side. -/
noncomputable def localSum [DecidableEq V] (w : Fin 6 → V) (S : Finset (Fin 6))
    (σ : Fin 6 → ℤˣ) (f : (Fin 3 → V) → ι) (j : (Fin 4 → V) → Fin (frameSize k J)) : k :=
  sumOn (localFaces w S 3) (fun f => (∏ q ∈ localFaces w S 3, qdim k (J (f q))) *
    sumOn (localFaces w S 4) (fun j => ∏ b ∈ Sᶜ,
      term (decide (σ b = 1)) (fun _ => canonicalFrames k J) f j (w ∘ b.succAbove)) j) f

/-- A function changed on an image, read through the map. -/
theorem updateFinset_comp {α α' β : Type*} [DecidableEq α] [DecidableEq α'] {φ : α → α'}
    (hφ : Function.Injective φ) {T : Finset α} {T' : Finset α'} (e : T ≃ T')
    (he : ∀ q : T, (e q : α') = φ q) (g : α' → β) (x : T → β) (p : α) :
    Function.updateFinset g T' (fun a => x (e.symm a)) (φ p) =
      Function.updateFinset (fun q => g (φ q)) T x p := by
  have hiff : φ p ∈ T' ↔ p ∈ T := by
    refine ⟨fun h => ?_, fun h => he ⟨p, h⟩ ▸ (e ⟨p, h⟩).2⟩
    have := he (e.symm ⟨φ p, h⟩)
    rw [Equiv.apply_symm_apply] at this
    exact hφ this ▸ (e.symm ⟨φ p, h⟩).2
  simp only [Function.updateFinset]
  by_cases hp : p ∈ T
  · rw [dif_pos (hiff.2 hp), dif_pos hp]
    exact congrArg x ((Equiv.symm_apply_eq _).2 (Subtype.ext (he ⟨p, hp⟩).symm))
  · rw [dif_neg (mt hiff.1 hp), dif_neg hp]

/-- The local factor on positions. -/
theorem localSum_eq [DecidableEq V] {w : Fin 6 → V} (hw : Function.Injective w)
    (S : Finset (Fin 6)) (σ : Fin 6 → ℤˣ) (f : (Fin 3 → V) → ι)
    (j : (Fin 4 → V) → Fin (frameSize k J)) :
    localSum k J w S σ f j =
      localSum k J id S σ (fun q => f (w ∘ q)) fun q => j (w ∘ q) := by
  classical
  have himg : ∀ m, localFaces w S m = (localFaces id S m).image (w ∘ ·) := fun m => by
    simp [localFaces, Function.comp_def]
  have hinj : ∀ m, Function.Injective fun q : Fin m → Fin 6 => w ∘ q :=
    fun m q q' h => funext fun a => hw (congrFun h a)
  let e : ∀ m, localFaces id S m ≃ localFaces w S m := fun m =>
    Equiv.ofBijective (fun q => ⟨w ∘ q.1, by rw [himg]; exact Finset.mem_image_of_mem _ q.2⟩)
      ⟨fun q q' h => Subtype.ext (hinj m (congrArg Subtype.val h)), fun p => by
        obtain ⟨q, hq, hqp⟩ := Finset.mem_image.1 (show p.1 ∈ (localFaces id S m).image (w ∘ ·) by
          rw [← himg]; exact p.2)
        exact ⟨⟨q, hq⟩, Subtype.ext hqp⟩⟩
  have hval : ∀ m (q : localFaces id S m), ((e m q : localFaces w S m) : Fin m → V) = w ∘ q :=
    fun _ _ => rfl
  unfold localSum
  symm
  refine sumOn_reindex (e 3) (fun _ => Equiv.refl ι) fun x => ?_
  simp only [Equiv.refl_apply]
  refine congr_arg₂ (· * ·) ?_ ?_
  · refine Finset.prod_bij (fun q _ => w ∘ q)
      (fun q hq => by rw [himg]; exact Finset.mem_image_of_mem _ hq)
      (fun q _ q' _ h => hinj 3 h) (fun p hp => ?_) fun q _ => by
        rw [updateFinset_comp (hinj 3) (e 3) (hval 3)]
    obtain ⟨q, hq, hqp⟩ := Finset.mem_image.1 (show p ∈ (localFaces id S 3).image (w ∘ ·) by
      rw [← himg]; exact hp)
    exact ⟨q, hq, hqp⟩
  refine sumOn_reindex (e 4) (fun _ => Equiv.refl _) fun y => ?_
  simp only [Equiv.refl_apply]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [term_comp _ _ _ _ w b.succAbove]
  exact term_congr (fun u _ => (updateFinset_comp (hinj 3) (e 3) (hval 3) f x _).symm)
    fun l => ⟨rfl, (updateFinset_comp (hinj 4) (e 4) (hval 4) j y _).symm⟩

variable [Nonempty ι] [LinearOrder V]

/-- The sum with the local factor split off. -/
theorem facetSum_eq_localSum {P Q : Finset (Fin 5 → V)} {w : Fin 6 → V} {S : Finset (Fin 6)}
    {σ σ' : Fin 6 → ℤˣ} (hP : Facets.IsClosed P) (h : Facets.Exchange P Q w S σ σ')
    (hw : StrictMono w) :
    facetSum k J P = familyDimension k J ^
        (((Facets.faces P 1).card : ℤ) - (Facets.faces P 2).card) *
      sumOn (Facets.faces P 3 \ localFaces w S 3) (fun f =>
        (∏ q ∈ Facets.faces P 3 \ localFaces w S 3, qdim k (J (f q))) *
        sumOn (Facets.faces P 4 \ localFaces w S 4) (fun j =>
          (∏ s ∈ Facets.faces P 5 \ localFaces w S 5,
            term (decide (s ∈ P)) (fun _ => canonicalFrames k J) f j s) *
          localSum k J w S σ f j) fun _ => 0) fun _ => Classical.arbitrary ι := by
  classical
  have hsub := localFaces_subset h hw
  rw [facetSum, facetSumWith]
  refine congrArg _ ?_
  conv_lhs => rw [← Finset.sdiff_union_of_subset (hsub 3), sumOn_union Finset.sdiff_disjoint]
  refine sumOn_congr fun f _ => ?_
  conv_lhs => rw [← Finset.sdiff_union_of_subset (hsub 4)]
  simp only [Finset.prod_union Finset.sdiff_disjoint, sumOn_union Finset.sdiff_disjoint,
    mul_assoc]
  rw [sumOn_mul fun x hx => Finset.prod_congr rfl fun q hq => by
    rw [hx q (Finset.mem_sdiff.1 hq).2]]
  refine congrArg _ ?_
  have hfac : ∀ (x : (Fin 3 → V) → ι) (j : (Fin 4 → V) → Fin (frameSize k J)),
      (∀ q ∉ localFaces w S 3, x q = f q) →
      sumOn (localFaces w S 4) (fun j => ∏ s ∈ Facets.faces P 5,
        term (decide (s ∈ P)) (fun _ => canonicalFrames k J) x j s) j =
      (∏ s ∈ Facets.faces P 5 \ localFaces w S 5,
          term (decide (s ∈ P)) (fun _ => canonicalFrames k J) f j s) *
        sumOn (localFaces w S 4) (fun j => ∏ b ∈ Sᶜ,
          term (decide (σ b = 1)) (fun _ => canonicalFrames k J) x j (w ∘ b.succAbove)) j := by
    intro x j hx
    rw [← sumOn_const_mul]
    refine sumOn_congr fun y hy => ?_
    rw [← Finset.prod_sdiff (hsub 5)]
    congr 1
    · refine Finset.prod_congr rfl fun s hs => ?_
      obtain ⟨hsP, hsl⟩ := Finset.mem_sdiff.1 hs
      have hout : ∀ {m : ℕ} (u : Fin m → Fin 5), s ∘ u ∉ localFaces w S m := fun u hc => by
        obtain ⟨v, hv, hvs⟩ := Finset.mem_image.1 hc
        refine hsl (mem_localFaces_five h hw hsP fun i hi => ?_)
        obtain ⟨a, -, ha⟩ := Finset.mem_image.1 ((Finset.mem_filter.1 hv).2.2.1 hi)
        exact ⟨u a, (congrFun hvs a).symm.trans (congrArg w ha)⟩
      exact term_congr (fun u _ => hx _ (hout u)) fun l => ⟨rfl, hy _ (hout _)⟩
    · rw [localFaces_five, Finset.prod_image fun a _ b _ e =>
        Fin.succAbove_left_injective (hw.injective.comp_left e)]
      refine Finset.prod_congr rfl fun b hb => ?_
      have hmem : w ∘ b.succAbove ∈ Facets.faces P 5 :=
        hsub 5 (by rw [localFaces_five]; exact Finset.mem_image_of_mem _ hb)
      congr 1
      rw [decide_eq_decide]
      rcases Int.units_eq_one_or (σ b) with hs | hs
      · have := (hP.comp_mem_iff hmem 1).1 (h.left_subset (Facets.mem_side.2
          ⟨b, hb, 1, by simp [hs], rfl⟩))
        simpa [hs] using this
      · have := (hP.comp_mem_iff hmem (Equiv.swap 0 1)).1 (h.left_subset (Facets.mem_side.2
          ⟨b, hb, Equiv.swap 0 1, by simp [hs], rfl⟩))
        simpa [hs, show (-1 : ℤˣ) ≠ 1 by decide] using this
  calc _ = sumOn (localFaces w S 3) (fun x => sumOn (Facets.faces P 4 \ localFaces w S 4)
        (fun j => (∏ q ∈ localFaces w S 3, qdim k (J (x q))) *
          ((∏ s ∈ Facets.faces P 5 \ localFaces w S 5,
              term (decide (s ∈ P)) (fun _ => canonicalFrames k J) f j s) *
            sumOn (localFaces w S 4) (fun j => ∏ b ∈ Sᶜ,
              term (decide (σ b = 1)) (fun _ => canonicalFrames k J) x j (w ∘ b.succAbove)) j))
        fun _ => 0) f := by
        refine sumOn_congr fun x hx => ?_
        rw [← sumOn_const_mul]
        exact sumOn_congr fun j _ => by rw [hfac x j hx]
    _ = _ := by
        unfold localSum sumOn
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring

/-- Equal local factors give equal sums. -/
theorem facetSum_eq_of_exchange (hN : familyDimension k J ≠ 0) {P Q : Finset (Fin 5 → V)}
    {w : Fin 6 → V} {S : Finset (Fin 6)} {σ σ' : Fin 6 → ℤˣ} (hP : Facets.IsClosed P)
    (hQ : Facets.IsClosed Q) (h : Facets.Exchange P Q w S σ σ') (hw : StrictMono w)
    (hloc : ∀ f j, familyDimension k J ^
        (((localFaces id S 1).card : ℤ) - (localFaces id S 2).card) * localSum k J id S σ f j =
      familyDimension k J ^
        (((localFaces id Sᶜ 1).card : ℤ) - (localFaces id Sᶜ 2).card) *
          localSum k J id Sᶜ σ' f j) :
    facetSum k J P = facetSum k J Q := by
  classical
  have hcard : ∀ (T : Finset (Fin 6)) m,
      (localFaces w T m).card = (localFaces id T m).card := fun T m => by
    have hi : Function.Injective fun q : Fin m → Fin 6 => w ∘ q :=
      fun q q' e => funext fun a => hw.injective (congrFun e a)
    simp [localFaces, Finset.card_image_of_injective _ hi]
  have hc : ∀ (T : Finset (Fin 6)) (R : Finset (Fin 5 → V)) m,
      localFaces w T m ⊆ Facets.faces R m → ((Facets.faces R m).card : ℤ) =
        (Facets.faces R m \ localFaces w T m).card + (localFaces id T m).card := fun T R m hs => by
    rw [← hcard T m, ← Nat.cast_add, Finset.card_sdiff_add_card_eq_card hs]
  rw [facetSum_eq_localSum hP h hw, facetSum_eq_localSum hQ h.symm hw,
    hc S P 1 (localFaces_subset h hw 1), hc S P 2 (localFaces_subset h hw 2),
    hc Sᶜ Q 1 (localFaces_subset h.symm hw 1), hc Sᶜ Q 2 (localFaces_subset h.symm hw 2)]
  simp only [← faces_sdiff_eq h hw]
  simp only [add_sub_add_comm, zpow_add₀ hN, mul_assoc]
  refine congrArg _ ?_
  rw [← sumOn_const_mul, ← sumOn_const_mul]
  refine sumOn_congr fun f _ => ?_
  rw [mul_left_comm, mul_left_comm (familyDimension k J ^ _)]
  refine congrArg _ ?_
  rw [← sumOn_const_mul, ← sumOn_const_mul]
  refine sumOn_congr fun j _ => ?_
  rw [mul_left_comm, mul_left_comm (familyDimension k J ^ _), localSum_eq hw.injective,
    localSum_eq hw.injective, hloc]
  refine congrArg₂ _ (Finset.prod_congr rfl fun s hs => congrArg (fun d => term d _ f j s) ?_) rfl
  obtain ⟨hs', hsl⟩ := Finset.mem_sdiff.1 hs
  obtain ⟨hsQ, hslQ⟩ := Finset.mem_sdiff.1 (mem_faces_sdiff h hw hs)
  rw [decide_eq_decide]
  exact ⟨mem_of_notMem_localFaces h hw hs' hsl, mem_of_notMem_localFaces h.symm hw hsQ hslQ⟩

end CraneYetter.Bridge
