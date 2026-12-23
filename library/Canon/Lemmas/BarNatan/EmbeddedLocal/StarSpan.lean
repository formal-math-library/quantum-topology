/-
Cobordisms that are disks but for the component through one port span the morphisms.
-/
import Canon.Lemmas.BarNatan.DottedSpan
import Canon.Lemmas.BarNatan.EmbeddedLocal.Attach

/-!
# Stars

Let `s` be a port of the cobordisms from `O` to `O'`.  A star at `s` is a cobordism without closed
components in which every component but the one through `s` is a disk.  By `4Tu`, with two disks on
the component through `s`, stars span the morphisms of `Cob³/l`.

## Main definitions and results

* `BarNatan.Cobordism.IsStar s C`: the cobordism `C` is a star at `s`.
* `BarNatan.Cob3l.starSpan_eq_top`: stars at `s` span the morphisms.
-/

open CategoryTheory Finset

namespace BarNatan

variable {k n : ℕ} {O O' : Smoothing k}

namespace Cobordism

/-- The cobordism `C` is a star at the port `s`: it has no closed component, and every component
that is not the one through `s` is a disk. -/
structure IsStar (s : Port O O') (C : Cobordism O O') : Prop where
  closed : C.closed = 0
  genus_eq_zero : ∀ x, ¬ C.rel.r s x → C.genus x = 0
  onCircle : ∀ x y, ¬ C.rel.r s x → C.rel.r x y → O.OnCircle O' x y

/-- How far a cobordism is from being a star at `s`. -/
def defect (s : Port O O') (C : Cobordism O O') : ℕ :=
  ∑ x, if C.rel.r s x then 0 else C.genus x + #(C.cls x)

/-- A cobordism with smaller components off `s` is nearer to being a star. -/
theorem defect_lt {s : Port O O'} {C C' : Cobordism O O'}
    (h : ∀ x, ¬ C'.rel.r s x → ¬ C.rel.r s x ∧ C'.genus x ≤ C.genus x ∧
      ∀ y, C'.rel.r x y → C.rel.r x y) {x : Port O O'} (hx : ¬ C.rel.r s x)
    (hx' : C'.rel.r s x ∨ C'.genus x < C.genus x ∨ ∃ y, C.rel.r x y ∧ ¬ C'.rel.r x y) :
    C'.defect s < C.defect s := by
  have hsub : ∀ y, ¬ C'.rel.r s y → C'.cls y ⊆ C.cls y := fun y hy z hz =>
    (mem_cls C).2 ((h y hy).2.2 z ((mem_cls C').1 hz))
  refine sum_lt_sum (fun y _ => ?_) ⟨x, mem_univ x, ?_⟩
  · split_ifs with h1 h2 h2
    · exact le_rfl
    · exact Nat.zero_le _
    · exact absurd h2 (h y h1).1
    · exact Nat.add_le_add (h y h1).2.1 (card_le_card (hsub y h1))
  · rw [if_neg hx]
    split_ifs with h1
    · exact Nat.add_pos_right _ (card_pos.2 ⟨x, (mem_cls C).2 (C.rel.refl x)⟩)
    · rcases hx' with h2 | h2 | ⟨y, h2, h3⟩
      · exact absurd h2 h1
      · exact Nat.add_lt_add_of_lt_of_le h2 (card_le_card (hsub x h1))
      · exact Nat.add_lt_add_of_le_of_lt (h x h1).2.1 (card_lt_card ⟨hsub x h1, fun h4 =>
          h3 ((mem_cls C').1 (h4 ((mem_cls C).2 h2)))⟩)

/-- Ports on one circle of the boundary curve lie on one component. -/
theorem rel_of_onCircle (C : Cobordism O O') {x y : Port O O'} (h : O.OnCircle O' x y) :
    C.rel.r x y :=
  (DottedCobordism.ofCobordism C).rel_of_onCircle h

/-- A component with a handle is obtained by attaching a tube to it. -/
theorem exists_eq_attach_self (C : Cobordism O O') {x : Port O O'} (hx : C.genus x ≠ 0) :
    ∃ C₀ : Cobordism O O', C = C₀.attach x x ∧ C₀.closed = C.closed ∧
      (∀ u v, C₀.rel.r u v ↔ C.rel.r u v) ∧ (∀ u, C₀.genus u ≤ C.genus u) ∧
      C₀.genus x < C.genus x := by
  let C₀ : Cobordism O O' :=
    { C with
      genus := fun u => C.genus u - if C.rel.r x u then 1 else 0
      genus_congr := fun u v h => by
        rw [C.genus_congr u v h, if_congr ⟨fun h' => C.rel.trans h' h,
          fun h' => C.rel.trans h' (C.rel.symm h)⟩ rfl rfl] }
  have h0 : C₀.genus x = C.genus x - 1 := congrArg (C.genus x - ·) (if_pos (C.rel.refl x))
  refine ⟨C₀, ext' (fun u v => ?_) (fun u => ?_) (C₀.attach_closed x x).symm, rfl,
    fun _ _ => Iff.rfl, fun u => Nat.sub_le _ _, by omega⟩
  · rw [attach_rel, or_self, or_self]
    exact ⟨Or.inl, fun h => h.elim id fun h => C.rel.trans (C.rel.symm h.1) h.2⟩
  · rw [attach_genus, if_congr (or_self_iff (a := C₀.rel.r x u)) rfl rfl, if_pos (C₀.rel.refl x),
      h0]
    split_ifs with h
    · have := C.genus_congr x u h
      omega
    · change _ = C.genus u - if C.rel.r x u then 1 else 0
      rw [if_neg h, Nat.sub_zero]

/-- A component with two boundary circles is obtained by attaching a tube between two pieces. -/
theorem exists_eq_attach_of_not_onCircle (C : Cobordism O O') {x y : Port O O'} (h : C.rel.r x y)
    (hxy : ¬ O.OnCircle O' x y) :
    ∃ C₀ : Cobordism O O', C = C₀.attach x y ∧ C₀.closed = C.closed ∧
      (∀ u v, C₀.rel.r u v ↔ C.rel.r u v ∧ (O.OnCircle O' x u ↔ O.OnCircle O' x v)) ∧
      ∀ u, C₀.genus u ≤ C.genus u := by
  have hon : ∀ {u v}, O.OnCircle O' u v → (O.OnCircle O' x u ↔ O.OnCircle O' x v) := fun h =>
    ⟨fun h' => O.onCircle_trans O' h' h, fun h' => O.onCircle_trans O' h' (O.onCircle_symm O' h)⟩
  let C₀ : Cobordism O O' :=
    { rel :=
        { r := fun u v => C.rel.r u v ∧ (O.OnCircle O' x u ↔ O.OnCircle O' x v)
          iseqv := ⟨fun u => ⟨C.rel.refl u, Iff.rfl⟩, fun h => ⟨C.rel.symm h.1, h.2.symm⟩,
            fun h h' => ⟨C.rel.trans h.1 h'.1, h.2.trans h'.2⟩⟩ }
      decRel := fun u v => inferInstanceAs (Decidable (_ ∧ (_ ↔ _)))
      rel_pair := fun i => ⟨C.rel_pair i, hon (O.sameCircle_pair O' i)⟩
      rel_pair' := fun i => ⟨C.rel_pair' i, hon (O.sameCircle_pair' O' i)⟩
      genus := fun u => if O.OnCircle O' x u then 0 else C.genus u
      genus_congr := fun u v h => by rw [C.genus_congr u v h.1, if_congr h.2 rfl rfl]
      closed := C.closed }
  have hneck : ∀ u, C₀.rel.r x u ∨ C₀.rel.r y u ↔ C.rel.r x u := fun u => by
    refine ⟨fun h' => h'.elim (fun h' => h'.1) fun h' => C.rel.trans h h'.1, fun h' => ?_⟩
    by_cases hu : O.OnCircle O' x u
    · exact Or.inl ⟨h', iff_of_true (O.onCircle_refl O' x) hu⟩
    · exact Or.inr ⟨C.rel.trans (C.rel.symm h) h', iff_of_false hxy hu⟩
  refine ⟨C₀, ext' (fun u v => ?_) (fun u => ?_) (C₀.attach_closed x y).symm, rfl,
    fun _ _ => Iff.rfl, fun u => ?_⟩
  · rw [attach_rel, hneck, hneck]
    refine ⟨fun h' => ?_, fun h' => h'.elim (fun h' => h'.1) fun h' =>
      C.rel.trans (C.rel.symm h'.1) h'.2⟩
    by_cases hu : C.rel.r x u
    · exact Or.inr ⟨hu, C.rel.trans hu h'⟩
    · exact Or.inl ⟨h', iff_of_false (fun h'' => hu (C.rel_of_onCircle h''))
        fun h'' => hu (C.rel.trans (C.rel_of_onCircle h'') (C.rel.symm h'))⟩
  · rw [attach_genus, if_congr (hneck u) rfl rfl, if_neg fun h' : C₀.rel.r x y =>
      hxy (h'.2.1 (O.onCircle_refl O' x))]
    change _ = if _ then (if _ then 0 else C.genus x) + (if _ then 0 else C.genus y) else
      if _ then 0 else C.genus u
    rw [if_pos (O.onCircle_refl O' x), if_neg hxy, zero_add]
    split_ifs with h1 h2
    · exact (C.genus_congr _ _ (C.rel.trans (C.rel.symm h) h1)).symm
    · exact absurd (C.rel_of_onCircle h2) h1
    · rfl
  · change (if _ then 0 else C.genus u) ≤ _
    split_ifs
    exacts [Nat.zero_le _, le_rfl]

/-- A cobordism that is not a star at `s`, but for closed components, comes from a simpler one by
attaching a tube off the component of `s`. -/
theorem exists_eq_attach {s : Port O O'} {C : Cobordism O O'}
    (h : ¬ ∀ x, ¬ C.rel.r s x → C.genus x = 0 ∧ ∀ y, C.rel.r x y → O.OnCircle O' x y) :
    ∃ (C₀ : Cobordism O O') (x y : Port O O'), C = C₀.attach x y ∧ C₀.closed = C.closed ∧
      ∀ p, (C₀.attach p s).defect s < C.defect s := by
  push Not at h
  obtain ⟨x, hx, h⟩ := h
  have key : ∀ {C₀ : Cobordism O O'}, (∀ u v, C₀.rel.r u v → C.rel.r u v) →
      (∀ u, C.rel.r s u → C₀.rel.r s u) → (∀ u, C₀.genus u ≤ C.genus u) →
      (C₀.genus x < C.genus x ∨ ∃ y, C.rel.r x y ∧ ¬ C₀.rel.r x y) →
      ∀ p, (C₀.attach p s).defect s < C.defect s := by
    intro C₀ h1 h2 h3 h4 p
    -- off the component of `s` the tube changes nothing
    have hoff : ∀ u, ¬ (C₀.attach p s).rel.r s u → ¬ (C₀.rel.r p u ∨ C₀.rel.r s u) := fun u hu h =>
      hu ((attach_rel C₀ p s s u).2 (Or.inr ⟨Or.inr (C₀.rel.refl s), h⟩))
    have hgenus : ∀ u, ¬ (C₀.attach p s).rel.r s u → (C₀.attach p s).genus u = C₀.genus u :=
      fun u hu => by rw [attach_genus, if_neg (hoff u hu)]
    have hrel : ∀ u v, ¬ (C₀.attach p s).rel.r s u → (C₀.attach p s).rel.r u v → C₀.rel.r u v :=
      fun u v hu h => ((attach_rel C₀ p s u v).1 h).resolve_right fun h => hoff u hu h.1
    refine defect_lt (fun u hu => ⟨fun h => hoff u hu (Or.inr (h2 u h)),
      (hgenus u hu).trans_le (h3 u), fun v h => h1 u v (hrel u v hu h)⟩) hx ?_
    by_cases hsx : (C₀.attach p s).rel.r s x
    · exact Or.inl hsx
    · rw [hgenus x hsx]
      exact Or.inr (h4.imp_right fun ⟨y, hy, hy'⟩ => ⟨y, hy, fun h => hy' (hrel x y hsx h)⟩)
  by_cases hg : C.genus x = 0
  · obtain ⟨y, hy, hxy⟩ := h hg
    obtain ⟨C₀, h0, h1, h2, h3⟩ := C.exists_eq_attach_of_not_onCircle hy hxy
    refine ⟨C₀, x, y, h0, h1, key (fun u v h => ((h2 u v).1 h).1) (fun u hu => (h2 s u).2 ⟨hu, ?_⟩)
      h3 (Or.inr ⟨y, hy, fun h => hxy (((h2 x y).1 h).2.1 (O.onCircle_refl O' x))⟩)⟩
    exact iff_of_false (fun h => hx (C.rel.symm (C.rel_of_onCircle h)))
      fun h => hx (C.rel.trans hu (C.rel.symm (C.rel_of_onCircle h)))
  · obtain ⟨C₀, h0, h1, h2, h3, h4⟩ := C.exists_eq_attach_self hg
    exact ⟨C₀, x, x, h0, h1, key (fun u v => (h2 u v).1) (fun u => (h2 s u).2) h3 (Or.inl h4)⟩

/-- The cobordism `C` together with a surface of genus `γ j` bounded by a further loop `j` of the
bottom, for each `j`. -/
def withLoops (C : Cobordism O O') (γ : Fin n → ℕ) : Cobordism (O.addLoops n) O' where
  rel := Setoid.ker
    (portExt (fun x => Sum.inl (C.cls x)) (Sum.inr : Fin n → Finset (Port O O') ⊕ _))
  decRel := fun p q => inferInstanceAs (Decidable (portExt (fun x => Sum.inl (C.cls x))
    (Sum.inr : Fin n → Finset (Port O O') ⊕ _) p = portExt (fun x => Sum.inl (C.cls x)) Sum.inr q))
  rel_pair := fun i => congrArg Sum.inl (C.cls_eq_of_rel (C.rel_pair i))
  rel_pair' := fun i => congrArg Sum.inl (C.cls_eq_of_rel (C.rel_pair' i))
  genus := portExt C.genus γ
  genus_congr := fun p q h => by
    have h' : portExt (fun x => Sum.inl (C.cls x)) (Sum.inr : Fin n → Finset (Port O O') ⊕ _) p =
      portExt (fun x => Sum.inl (C.cls x)) Sum.inr q := h
    rcases exists_oldPort_or_newPort p with ⟨x, rfl⟩ | ⟨j, rfl⟩ <;>
      rcases exists_oldPort_or_newPort q with ⟨y, rfl⟩ | ⟨j', rfl⟩ <;>
      simp only [portExt_oldPort, portExt_newPort, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq] at h' ⊢
    · exact C.genus_congr x y (C.rel.symm ((mem_cls _).1 ((cls_eq_iff_mem C).1 h')))
    · rw [h']
  closed := C.closed

/-- The components of `C` are kept when surfaces on further loops are added. -/
theorem withLoops_rel_oldPort (C : Cobordism O O') (γ : Fin n → ℕ) (x y : Port O O') :
    (C.withLoops γ).rel.r (oldPort n x) (oldPort n y) ↔ C.rel.r x y := by
  change portExt (fun x => Sum.inl (C.cls x)) (Sum.inr : Fin n → Finset (Port O O') ⊕ _)
    (oldPort n x) = portExt (fun x => Sum.inl (C.cls x)) Sum.inr (oldPort n y) ↔ _
  rw [portExt_oldPort, portExt_oldPort, Sum.inl.injEq]
  exact ⟨fun h => C.rel.symm ((mem_cls _).1 ((cls_eq_iff_mem C).1 h)), C.cls_eq_of_rel⟩

/-- A further loop bounds a component of its own. -/
theorem withLoops_rel_newPort (C : Cobordism O O') (γ : Fin n → ℕ) (j : Fin n)
    (p : Port (O.addLoops n) O') :
    (C.withLoops γ).rel.r (newPort O O' j) p ↔ p = newPort O O' j := by
  change portExt (fun x => Sum.inl (C.cls x)) (Sum.inr : Fin n → Finset (Port O O') ⊕ _)
    (newPort O O' j) = portExt (fun x => Sum.inl (C.cls x)) Sum.inr p ↔ _
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rcases exists_oldPort_or_newPort p with ⟨x, rfl⟩ | ⟨j', rfl⟩
  · rw [portExt_oldPort, portExt_newPort] at h
    exact nomatch h
  · rw [portExt_newPort, portExt_newPort] at h
    rw [Sum.inr_injective h]

/-- Surfaces on further loops become closed components when these loops are capped. -/
theorem capOff_withLoops (C : Cobordism O O') (γ : Fin n → ℕ) :
    (C.withLoops γ).capOff (fun _ => 0) = C.withClosed (C.closed + univ.val.map γ) := by
  refine ext' (withLoops_rel_oldPort C γ) (fun x => ?_) ?_
  · change portExt C.genus γ (oldPort n x) + Finset.sum _ _ = C.genus x
    rw [portExt_oldPort, sum_const_zero, add_zero]
  · change C.closed + Multiset.map _ _ = C.closed + _
    have hcls : ∀ j, (C.withLoops γ).cls (newPort O O' j) = {newPort O O' j} := fun j =>
      ext fun p => by rw [mem_cls, withLoops_rel_newPort, mem_singleton]
    have h : (univ.image (C.withLoops γ).cls).filter (fun K => ∀ x, oldPort n x ∉ K) =
        univ.map ⟨fun j : Fin n => {newPort O O' j}, fun i j h =>
          O.newLoop_injective (Sum.inl_injective (Sum.inr_injective (singleton_injective h)))⟩ := by
      ext K
      simp only [mem_filter, mem_image, mem_univ, true_and, mem_map]
      constructor
      · rintro ⟨⟨p, rfl⟩, hp⟩
        rcases exists_oldPort_or_newPort p with ⟨x, rfl⟩ | ⟨j, rfl⟩
        · exact absurd ((mem_cls _).2 ((C.withLoops γ).rel.refl _)) (hp x)
        · exact ⟨j, (hcls j).symm⟩
      · rintro ⟨j, rfl⟩
        refine ⟨⟨_, hcls j⟩, fun x hx => ?_⟩
        have h := congrArg (portExt (fun _ => false) fun _ => true) (mem_singleton.1 hx)
        rw [portExt_oldPort, portExt_newPort] at h
        exact nomatch h
    rw [h, map_val, Multiset.map_map]
    refine congrArg (C.closed + ·) (Multiset.map_congr rfl fun j _ => ?_)
    change sup {newPort O O' j} (portExt C.genus γ) + Finset.sum _ _ = γ j
    rw [sup_singleton, portExt_newPort, sum_const_zero, add_zero]

/-- A closed component is a surface on a further loop that is capped. -/
theorem capOff_withLoops_one (C : Cobordism O O') {g : ℕ} {c : Multiset ℕ}
    (h : C.closed = g ::ₘ c) :
    ((C.withClosed c).withLoops fun _ : Fin 1 => g).capOff (fun _ => 0) = C := by
  rw [capOff_withLoops]
  refine ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (Eq.trans ?_ h.symm)
  exact (Multiset.add_comm c {g}).trans (Multiset.singleton_add g c)

/-- Ports on one circle of the boundary curve with further loops are on one circle without them. -/
theorem onCircle_of_oldPort {x y : Port O O'}
    (h : (O.addLoops n).OnCircle O' (oldPort n x) (oldPort n y)) : O.OnCircle O' x y := by
  rcases x with i | l | l <;> rcases y with j | m | m
  · exact h
  · exact h
  · exact h
  · exact h
  · exact congrArg Sum.inl (O.oldLoop_injective (Sum.inl_injective h))
  · exact nomatch h
  · exact h
  · exact nomatch h
  · exact congrArg Sum.inr (Sum.inr_injective h)

end Cobordism

namespace Cob3l

open Cobordism

/-- The combinations of stars at `s`. -/
noncomputable def starSpan (s : Port O O') : Submodule ℤ (Cob3l.of O ⟶ Cob3l.of O') :=
  Submodule.span ℤ {f | ∃ C : Cobordism O O', C.IsStar s ∧ Cob3l.homMk C = f}

/-- A cobordism without closed components is a combination of stars. -/
theorem homMk_mem_starSpan_of_closed (s : Port O O') (C : Cobordism O O') (hC : C.closed = 0) :
    Cob3l.homMk C ∈ starSpan s := by
  induction h : C.defect s using Nat.strong_induction_on generalizing C with
  | _ d ih =>
    subst h
    by_cases hs : ∀ x, ¬ C.rel.r s x → C.genus x = 0 ∧ ∀ y, C.rel.r x y → O.OnCircle O' x y
    · exact Submodule.subset_span
        ⟨C, ⟨hC, fun x hx => (hs x hx).1, fun x y hx => (hs x hx).2 y⟩, rfl⟩
    · obtain ⟨C₀, x, y, rfl, h0, h⟩ := exists_eq_attach hs
      have h1 : ∀ p, Cob3l.homMk (C₀.attach p s) ∈ starSpan s := fun p =>
        ih _ (h p) _ ((attach_closed C₀ p s).trans (h0.trans hC)) rfl
      rw [eq_sub_of_add_eq (homMk_attach C₀ x y s s)]
      exact sub_mem (add_mem (h1 x) (h1 y)) (h1 s)

/-- Capping further loops takes combinations of stars to combinations of stars. -/
theorem comp_mem_starSpan (s : Port O O') {f : Cob3l.of (O.addLoops n) ⟶ Cob3l.of O'}
    (hf : f ∈ starSpan (oldPort n s)) :
    Cob3l.homMk (disksOn O fun _ : Fin n => 0) ≫ f ∈ starSpan s := by
  induction hf using Submodule.span_induction with
  | zero =>
    rw [Limits.comp_zero]
    exact zero_mem _
  | add f g _ _ hf hg =>
    rw [Preadditive.comp_add]
    exact add_mem hf hg
  | smul c f _ hf =>
    rw [Preadditive.comp_zsmul]
    exact Submodule.smul_mem _ c hf
  | mem f hf =>
    obtain ⟨C, hC, rfl⟩ := hf
    rw [Cob3l.homMk_comp, disksOn_comp]
    by_cases h : (C.capOff fun _ => 0).closed = 0
    · refine Submodule.subset_span ⟨_, ⟨h, fun x hx => ?_, fun x y hx hxy => ?_⟩, rfl⟩
      · change C.genus (oldPort n x) + Finset.sum _ _ = 0
        rw [sum_const_zero, add_zero]
        exact hC.genus_eq_zero _ hx
      · exact onCircle_of_oldPort (hC.onCircle _ _ hx hxy)
    · obtain ⟨g, hg⟩ := Multiset.exists_mem_of_ne_zero h
      have hcl : (C.capOff fun _ => 0).closed = C.closed + _ := rfl
      rw [hcl, hC.closed, zero_add] at hg
      obtain ⟨K, hK, rfl⟩ := Multiset.mem_map.1 hg
      obtain ⟨hK, hs⟩ := mem_filter.1 (mem_def.2 hK)
      obtain ⟨p, -, rfl⟩ := mem_image.1 hK
      have hp : ¬ C.rel.r (oldPort n s) p := fun hp => hs s ((mem_cls C).2 (C.rel.symm hp))
      rw [sum_const_zero, add_zero, sup_genus_cls, hC.genus_eq_zero p hp] at hg
      rw [homMk_eq_zero_of_sphere _ (hcl ▸ Multiset.mem_add.2 (Or.inr hg))]
      exact zero_mem _

/-- **Stars at a port span the morphisms.** -/
theorem homMk_mem_starSpan (s : Port O O') (C : Cobordism O O') : Cob3l.homMk C ∈ starSpan s := by
  induction h : C.closed using Multiset.induction generalizing O C with
  | empty => exact homMk_mem_starSpan_of_closed s C h
  | cons g c ih =>
    rw [← C.capOff_withLoops_one h, ← disksOn_comp, ← Cob3l.homMk_comp]
    exact comp_mem_starSpan s (ih _ _ rfl)

/-- **Stars at a port span the morphisms.** -/
theorem starSpan_eq_top (s : Port O O') : starSpan s = ⊤ := by
  refine top_unique fun f _ => ?_
  induction f using Cob3l.hom_induction with
  | zero => exact zero_mem _
  | homMk C => exact homMk_mem_starSpan s C
  | add f g hf hg => exact add_mem (hf trivial) (hg trivial)
  | neg f hf => exact neg_mem (hf trivial)

end Cob3l

end BarNatan
