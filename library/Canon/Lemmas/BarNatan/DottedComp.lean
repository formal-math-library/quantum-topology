/-
The composition of dotted cobordisms is unital and associative.
-/
import Canon.BarNatan.DottedCobordism
import Canon.Lemmas.BarNatan.CompAssoc

/-!
# The laws of the composition of dotted cobordisms

Replacing every dot of a dotted cobordism by `N` handles gives a cobordism,
`BarNatan.DottedCobordism.weigh N`.  These maps are compatible with composition
(`BarNatan.DottedCobordism.weigh_comp`) and with identities
(`BarNatan.DottedCobordism.weigh_id`), and together they determine the dotted cobordism
(`BarNatan.DottedCobordism.eq_of_weigh_eq`).  The unit laws and the associativity of the
composition of dotted cobordisms therefore follow from those of cobordisms:
`BarNatan.DottedCobordism.id_comp`, `BarNatan.DottedCobordism.comp_id` and
`BarNatan.DottedCobordism.comp_assoc`.
-/

/-- A map of multisets that is injective on the elements of two multisets separates them. -/
theorem Multiset.eq_of_map_eq_map_of_injOn {α β : Type*} (f : α → β) {s t : Multiset α}
    (hf : ∀ a, a ∈ s ∨ a ∈ t → ∀ b, b ∈ s ∨ b ∈ t → f a = f b → a = b)
    (h : s.map f = t.map f) : s = t := by
  classical
  have key : ∀ (u : Multiset α) (a : α), (∀ b ∈ u, f b = f a → b = a) →
      (u.map f).count (f a) = u.count a := by
    intro u a hu
    rw [Multiset.count_map, Multiset.count_eq_card_filter_eq]
    congr 1
    refine Multiset.filter_congr fun b hb => ⟨fun e => (hu b hb e.symm).symm, fun e => ?_⟩
    rw [e]
  ext a
  by_cases ha : a ∈ s ∨ a ∈ t
  · rw [← key s a fun b hb e => hf b (Or.inl hb) a ha e,
      ← key t a fun b hb e => hf b (Or.inr hb) a ha e, h]
  · rw [Multiset.count_eq_zero_of_notMem fun h' => ha (Or.inl h'),
      Multiset.count_eq_zero_of_notMem fun h' => ha (Or.inr h')]

namespace BarNatan

namespace DottedCobordism

variable {k : ℕ} {O O' O'' O''' : Smoothing k}

/-- The cobordism in which every dot is replaced by `N` handles: a component of genus `g` with
`d` dots becomes a component of genus `g + N * d`. -/
def weigh (N : ℕ) (C : DottedCobordism O O') : Cobordism O O' where
  rel := C.rel
  decRel := C.decRel
  rel_pair := C.rel_pair
  rel_pair' := C.rel_pair'
  genus := fun x => C.genus x + N * C.dots x
  genus_congr := fun x y h => by rw [C.genus_congr x y h, C.dots_congr x y h]
  closed := C.closed.map fun c => c.1 + N * c.2

/-- The number of dots is constant on a component, so its supremum over the component is its
value. -/
theorem sup_dots_cls (C : DottedCobordism O O') (x : Port O O') :
    (C.toCobordism.cls x).sup C.dots = C.dots x := by
  refine le_antisymm (Finset.sup_le fun y hy => ?_) (Finset.le_sup (f := C.dots) ?_)
  · exact (C.dots_congr x y ((Cobordism.mem_cls C.toCobordism).1 hy)).ge
  · exact (Cobordism.mem_cls C.toCobordism).2 (C.rel.refl x)

/-- A handle lowers the weight of a component by two. -/
theorem partWeight_add (g d : ℕ) (K : Finset (Port O O')) :
    partWeight O O' (g + d) K = partWeight O O' g K - 2 * d := by
  unfold partWeight
  push_cast
  ring

/-- The weight of a piece of `C.weigh N`: each dot of the piece lowers it by `2 * N`. -/
theorem partWeight_weigh (N : ℕ) (C : DottedCobordism O O') (p : Port O O') :
    partWeight O O' (((C.weigh N).cls p).sup (C.weigh N).genus) ((C.weigh N).cls p) =
      partWeight O O' ((C.toCobordism.cls p).sup C.toCobordism.genus) (C.toCobordism.cls p) -
        2 * N * ((C.toCobordism.cls p).sup C.dots : ℕ) := by
  rw [Cobordism.sup_genus_cls, Cobordism.sup_genus_cls, sup_dots_cls]
  change partWeight O O' (C.genus p + N * C.dots p) (C.toCobordism.cls p) =
    partWeight O O' (C.genus p) (C.toCobordism.cls p) - 2 * N * (C.dots p : ℕ)
  rw [partWeight_add]
  push_cast
  ring

/-- The weight of a glued component of `C.weigh N` and `C'.weigh N`: each dot of the component
lowers it by `2 * N`. -/
theorem glueWeight_weigh (N : ℕ) (C : DottedCobordism O O') (C' : DottedCobordism O' O'')
    (K : Finset (Cobordism.Mid O O' O'')) :
    (C.weigh N).glueWeight (C'.weigh N) K =
      C.toCobordism.glueWeight C'.toCobordism K - 2 * N * (C.glueDots C' K : ℕ) := by
  have h1 : ∀ r ∈ (Finset.univ.filter fun p => Cobordism.lowPort O'' p ∈ K).image
      C.toCobordism.cls,
      partWeight O O' (r.sup (C.weigh N).genus) r =
        partWeight O O' (r.sup C.toCobordism.genus) r - 2 * N * (r.sup C.dots : ℕ) := by
    intro r hr
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hr
    exact partWeight_weigh N C p
  have h2 : ∀ r ∈ (Finset.univ.filter fun p => Cobordism.upPort O p ∈ K).image
      C'.toCobordism.cls,
      partWeight O' O'' (r.sup (C'.weigh N).genus) r =
        partWeight O' O'' (r.sup C'.toCobordism.genus) r - 2 * N * (r.sup C'.dots : ℕ) := by
    intro r hr
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hr
    exact partWeight_weigh N C' p
  unfold glueDots
  change (∑ r ∈ (Finset.univ.filter fun p => Cobordism.lowPort O'' p ∈ K).image
      C.toCobordism.cls, partWeight O O' (r.sup (C.weigh N).genus) r) +
    (∑ r ∈ (Finset.univ.filter fun p => Cobordism.upPort O p ∈ K).image
      C'.toCobordism.cls, partWeight O' O'' (r.sup (C'.weigh N).genus) r) = _
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold Cobordism.glueWeight
  push_cast
  ring

/-- The components of the stack of `C.weigh N` and `C'.weigh N` are those of the stack of the
underlying cobordisms. -/
theorem glueCls_weigh (N : ℕ) (C : DottedCobordism O O') (C' : DottedCobordism O' O'')
    (z : Cobordism.Mid O O' O'') :
    (C.weigh N).glueCls (C'.weigh N) z = C.toCobordism.glueCls C'.toCobordism z :=
  rfl

/-- The genus of a glued component of `C.weigh N` and `C'.weigh N`: each dot of the component
adds `N` handles. -/
theorem glueGenus_weigh (N : ℕ) (C : DottedCobordism O O') (C' : DottedCobordism O' O'')
    (z : Cobordism.Mid O O' O'') :
    (C.weigh N).glueGenus (C'.weigh N) (C.toCobordism.glueCls C'.toCobordism z) =
      C.toCobordism.glueGenus C'.toCobordism (C.toCobordism.glueCls C'.toCobordism z) +
        N * C.glueDots C' (C.toCobordism.glueCls C'.toCobordism z) := by
  have h1 := Cobordism.two_mul_glueGenus (C.weigh N) (C'.weigh N) z
  have h2 := Cobordism.two_mul_glueGenus C.toCobordism C'.toCobordism z
  rw [glueCls_weigh, glueWeight_weigh] at h1
  have h3 : (2 : ℤ) * N * (C.glueDots C' (C.toCobordism.glueCls C'.toCobordism z) : ℕ) =
      2 * ((N * C.glueDots C' (C.toCobordism.glueCls C'.toCobordism z) : ℕ) : ℤ) := by
    push_cast
    ring
  rw [h3] at h1
  omega

/-- **Replacing dots by handles is compatible with composition.** -/
theorem weigh_comp (N : ℕ) (C : DottedCobordism O O') (C' : DottedCobordism O' O'') :
    (C.comp C').weigh N = (C.weigh N).comp (C'.weigh N) := by
  refine Cobordism.ext' (fun x y => Iff.rfl) (fun x => ?_) ?_
  · exact (glueGenus_weigh N C C' (Cobordism.keepPort O' x)).symm
  · change (C.closed + C'.closed + _).map _ = C.closed.map _ + C'.closed.map _ + _
    rw [Multiset.map_add, Multiset.map_add, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun K hK => ?_
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hK).1
    exact (glueGenus_weigh N C C' z).symm

/-- Replacing the dots of the product cobordism by handles gives the product cobordism: it has
no dots. -/
theorem weigh_id (N : ℕ) (O : Smoothing k) :
    (DottedCobordism.id O).weigh N = Cobordism.id O :=
  Cobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) rfl

/-- Replacing the dots of a cobordism without dots by handles gives the cobordism back. -/
theorem weigh_ofCobordism (N : ℕ) (C : Cobordism O O') : (ofCobordism C).weigh N = C := by
  refine Cobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) ?_
  change (C.closed.map _).map _ = C.closed
  rw [Multiset.map_map]
  exact Multiset.map_id' _

/-- **A dotted cobordism is determined by the cobordisms obtained from it by replacing every dot
by `N` handles**, for all `N`. -/
theorem eq_of_weigh_eq {C D : DottedCobordism O O'} (h : ∀ N, C.weigh N = D.weigh N) : C = D := by
  have h0 := h 0
  have h1 := h 1
  refine ext' (fun x y => ?_) (fun x => ?_) (fun x => ?_) ?_
  · have hr : (C.weigh 0).rel = (D.weigh 0).rel := by rw [h0]
    exact Setoid.ext_iff.1 hr x y
  · have hg := congrArg (fun E : Cobordism O O' => E.genus x) h0
    simpa [weigh] using hg
  · have hg := congrArg (fun E : Cobordism O O' => E.genus x) h0
    have hd := congrArg (fun E : Cobordism O O' => E.genus x) h1
    simp only [weigh, zero_mul, add_zero, one_mul] at hg hd
    omega
  · set M := (C.closed.map Prod.fst).sum + (D.closed.map Prod.fst).sum + 1 with hM
    have hlt : ∀ c : ℕ × ℕ, c ∈ C.closed ∨ c ∈ D.closed → c.1 < M := by
      rintro c (hc | hc)
      · have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.fst hc)
        omega
      · have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.fst hc)
        omega
    refine Multiset.eq_of_map_eq_map_of_injOn (fun c : ℕ × ℕ => c.1 + M * c.2) ?_
      (congrArg Cobordism.closed (h M))
    intro a ha b hb hab
    have h1 : (a.1 + M * a.2) % M = (b.1 + M * b.2) % M := congrArg (· % M) hab
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hlt a ha),
      Nat.mod_eq_of_lt (hlt b hb)] at h1
    have h2 : M * a.2 = M * b.2 := by
      have hab' : a.1 + M * a.2 = b.1 + M * b.2 := hab
      omega
    exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_left (by omega) h2)

/-- The product cobordism placed below a dotted cobordism gives it back. -/
theorem id_comp (C : DottedCobordism O O') : (DottedCobordism.id O).comp C = C :=
  eq_of_weigh_eq fun N => by rw [weigh_comp, weigh_id, Cobordism.id_comp]

/-- The product cobordism placed atop a dotted cobordism gives it back. -/
theorem comp_id (C : DottedCobordism O O') : C.comp (DottedCobordism.id O') = C :=
  eq_of_weigh_eq fun N => by rw [weigh_comp, weigh_id, Cobordism.comp_id]

/-- The composition of dotted cobordisms is associative. -/
theorem comp_assoc (C : DottedCobordism O O') (C' : DottedCobordism O' O'')
    (C'' : DottedCobordism O'' O''') : (C.comp C').comp C'' = C.comp (C'.comp C'') :=
  eq_of_weigh_eq fun N => by
    rw [weigh_comp, weigh_comp, weigh_comp, weigh_comp, Cobordism.comp_assoc]

/-- Forgetting the dots is replacing them by no handles. -/
theorem weigh_zero (C : DottedCobordism O O') : C.weigh 0 = C.toCobordism := by
  refine Cobordism.ext' (fun _ _ => Iff.rfl) (fun x => ?_) ?_
  · change C.genus x + 0 * C.dots x = C.genus x
    rw [zero_mul, add_zero]
  · change C.closed.map _ = C.closed.map _
    refine Multiset.map_congr rfl fun c _ => ?_
    rw [zero_mul, add_zero]

/-- Forgetting the dots is compatible with composition. -/
theorem toCobordism_comp (C : DottedCobordism O O') (C' : DottedCobordism O' O'') :
    (C.comp C').toCobordism = C.toCobordism.comp C'.toCobordism := by
  rw [← weigh_zero, weigh_comp, weigh_zero, weigh_zero]

/-- A cobordism without dots placed atop another is their composite, without dots. -/
theorem ofCobordism_comp (C : Cobordism O O') (C' : Cobordism O' O'') :
    ofCobordism (C.comp C') = (ofCobordism C).comp (ofCobordism C') :=
  eq_of_weigh_eq fun N => by
    rw [weigh_comp, weigh_ofCobordism, weigh_ofCobordism, weigh_ofCobordism]

end DottedCobordism

end BarNatan
