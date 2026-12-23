import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.Line

/-!
# Based maps acting on one factor

For a homeomorphism `c : X × E ≃ₜ E`, a based map of `X ∪ ∞` acts on `E ∪ ∞` through the first
factor, and a based map of `E ∪ ∞` through the second one (its suspension).
-/

open Topology OnePoint Set

namespace ComplementaryLemmas.EquivariantStems

variable {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]

namespace BasedMap

/-- The map `k ∧ G` on `E ∪ ∞`, where `E` is identified with `X × E`. -/
def along (c : X × E ≃ₜ E) (k : BasedMap X X) (G : BasedMap E E) : BasedMap E E :=
  (ofFun c).comp ((k.smash G).comp (ofFun c.symm))

lemma along_apply (c : X × E ≃ₜ E) (k : BasedMap X X) (G : BasedMap E E) (p : X × E) :
    along c k G (c p) = (ofFun c).extend (k.smash G p) := by
  simp [along, comp_apply]

lemma along_coe {c : X × E ≃ₜ E} {k : BasedMap X X} {G : BasedMap E E} {x x' : X} {e e' : E}
    (h : k x = x') (h' : G e = e') : along c k G (c (x, e)) = c (x', e') := by
  rw [along_apply, smash_apply_coe h h']; rfl

lemma along_left {c : X × E ≃ₜ E} {k : BasedMap X X} (G : BasedMap E E) {x : X} (e : E)
    (h : k x = ∞) : along c k G (c (x, e)) = ∞ := by
  rw [along_apply, smash_apply_left _ _ h]; rfl

lemma along_right {c : X × E ≃ₜ E} (k : BasedMap X X) {G : BasedMap E E} (x : X) {e : E}
    (h : G e = ∞) : along c k G (c (x, e)) = ∞ := by
  rw [along_apply, smash_apply_right _ _ h]; rfl

lemma ext_along (c : X × E ≃ₜ E) {F G : BasedMap E E} (h : ∀ x e, F (c (x, e)) = G (c (x, e))) :
    F = G := ext fun e => by
  obtain ⟨⟨x, e⟩, rfl⟩ := c.surjective e
  exact h x e

lemma along_mul (c : X × E ≃ₜ E) (k k' : BasedMap X X) (G G' : BasedMap E E) :
    along c (k * k') (G * G') = along c k G * along c k' G' := by
  refine ext_along c fun x e => ?_
  obtain h | ⟨x', h⟩ := k'.eq_infty_or x
  · rw [mul_apply, along_left _ _ h, along_left _ _ (by simp [mul_apply, h])]; rfl
  obtain h' | ⟨e', h'⟩ := G'.eq_infty_or e
  · rw [mul_apply, along_right _ _ h', along_right _ _ (by simp [mul_apply, h'])]; rfl
  rw [mul_apply, along_coe h h', extend_coe, along_apply, along_apply]
  congr 1
  simp [smash, mul_apply, h, h']

lemma along_one (c : X × E ≃ₜ E) : along c 1 1 = 1 :=
  ext_along c fun _ _ => along_coe rfl rfl

/-- The suspension of a based map of `E ∪ ∞`, again as a based map of `E ∪ ∞`. -/
def shift (c : X × E ≃ₜ E) : BasedMap E E →* BasedMap E E where
  toFun G := along c 1 G
  map_one' := along_one c
  map_mul' G G' := by rw [← along_mul, one_mul]

/-- A based map of `X ∪ ∞` acting on the first factor. -/
def first (c : X × E ≃ₜ E) : BasedMap X X →* BasedMap E E where
  toFun k := along c k 1
  map_one' := along_one c
  map_mul' G G' := by rw [← along_mul, one_mul]

lemma shift_mul_first (c : X × E ≃ₜ E) (G : BasedMap E E) (k : BasedMap X X) :
    shift c G * first c k = along c k G := by
  change along c 1 G * along c k 1 = _
  rw [← along_mul, one_mul, mul_one]

lemma first_mul_shift (c : X × E ≃ₜ E) (G : BasedMap E E) (k : BasedMap X X) :
    first c k * shift c G = along c k G := by
  change along c k 1 * along c 1 G = _
  rw [← along_mul, one_mul, mul_one]

lemma first_comm_shift (c : X × E ≃ₜ E) (G : BasedMap E E) (k : BasedMap X X) :
    first c k * shift c G = shift c G * first c k := by
  rw [first_mul_shift, shift_mul_first]

lemma shift_coe {c : X × E ≃ₜ E} {G : BasedMap E E} {e e' : E} (h : G e = e') (x : X) :
    shift c G (c (x, e)) = c (x, e') := along_coe rfl h

lemma shift_infty {c : X × E ≃ₜ E} {G : BasedMap E E} {e : E} (h : G e = ∞) (x : X) :
    shift c G (c (x, e)) = ∞ := along_right _ _ h

lemma first_coe {c : X × E ≃ₜ E} {k : BasedMap X X} {x x' : X} (h : k x = x') (e : E) :
    first c k (c (x, e)) = c (x', e) := along_coe h rfl

lemma first_infty {c : X × E ≃ₜ E} {k : BasedMap X X} {x : X} (h : k x = ∞) (e : E) :
    first c k (c (x, e)) = ∞ := along_left _ _ h

lemma first_congr (c : X × E ≃ₜ E) {k k' : BasedMap X X} {x : X} (h : k x = k' x) (e : E) :
    first c k (c (x, e)) = first c k' (c (x, e)) := by
  obtain h' | ⟨x', h'⟩ := k'.eq_infty_or x
  · rw [first_infty h', first_infty (h.trans h')]
  · rw [first_coe h', first_coe (h.trans h')]

lemma first_union (c : X × E ≃ₜ E) {k k' : BasedMap X X} (h : Disj k k') :
    first c (k.union k') = (first c k).union (first c k') := by
  refine ext_along c fun x e => ?_
  rcases h x with h | h
  · rw [union_of_left (first_infty h e)]
    exact first_congr c (union_of_left h) e
  · rw [union_of_right (first_infty h e)]
    exact first_congr c (union_of_right h) e

lemma first_disj (c : X × E ≃ₜ E) {k k' : BasedMap X X} (h : Disj k k') :
    Disj (first c k) (first c k') := fun e => by
  obtain ⟨⟨x, e⟩, rfl⟩ := c.surjective e
  exact (h x).imp (fun h => first_infty h e) fun h => first_infty h e

lemma first_zero (c : X × E ≃ₜ E) : first c 0 = 0 :=
  ext_along c fun _ e => first_infty rfl e

lemma shift_zero (c : X × E ≃ₜ E) : shift c 0 = 0 :=
  ext_along c fun x _ => shift_infty rfl x

/-- Two ways of splitting off a factor that do not interfere. -/
def Splits (c : X × E ≃ₜ E) (c' : Y × E ≃ₜ E) : Prop :=
  ∀ x y e, c (x, c' (y, e)) = c' (y, c (x, e))

lemma along_along {c : X × E ≃ₜ E} {c' : Y × E ≃ₜ E} (h : Splits c c') (k : BasedMap X X)
    (k' : BasedMap Y Y) (G : BasedMap E E) :
    along c k (along c' k' G) = along c' k' (along c k G) := by
  refine ext_along c fun x e => ?_
  obtain ⟨⟨y, e⟩, rfl⟩ := c'.surjective e
  obtain hx | ⟨x', hx⟩ := k.eq_infty_or x
  · rw [along_left _ _ hx, h, along_right _ _ (along_left _ _ hx)]
  obtain hy | ⟨y', hy⟩ := k'.eq_infty_or y
  · rw [h, along_left _ _ hy, ← h, along_right _ _ (along_left _ _ hy)]
  obtain he | ⟨e', he⟩ := G.eq_infty_or e
  · rw [along_right _ _ (along_right _ _ he), h, along_right _ _ (along_right _ _ he)]
  · rw [along_coe hx (along_coe hy he), h, h, along_coe hy (along_coe hx he)]

section Family

variable {T : Type*} [TopologicalSpace T] [T2Space T] [CompactSpace T] [T2Space X] [T2Space E]

lemma continuous_extend_homeomorph (h : X ≃ₜ E) : Continuous (ofFun h).extend :=
  continuous_extend_ofFun h.continuous h.symm.continuous h.symm_apply_apply

lemma IsFamily.along (c : X × E ≃ₜ E) {k : T → BasedMap X X} {G : T → BasedMap E E}
    (hk : IsFamily k) (hG : IsFamily G) : IsFamily fun t => along c (k t) (G t) :=
  (isFamily_const (continuous_extend_homeomorph c)).comp
    ((hk.smash hG).comp (isFamily_const (continuous_extend_homeomorph c.symm)))

omit [T2Space T] [CompactSpace T] in
lemma isFamily_one : IsFamily fun _ : T => (1 : BasedMap E E) :=
  isFamily_const (continuous_extend_homeomorph (Homeomorph.refl E))

lemma IsFamily.shift (c : X × E ≃ₜ E) {G : T → BasedMap E E} (hG : IsFamily G) :
    IsFamily fun t => BasedMap.shift c (G t) := isFamily_one.along c hG

lemma IsFamily.first (c : X × E ≃ₜ E) {k : T → BasedMap X X} (hk : IsFamily k) :
    IsFamily fun t => BasedMap.first c (k t) := hk.along c isFamily_one

end Family

/-- Splitting off the factor twice. -/
def double (c : X × E ≃ₜ E) : (X × X) × E ≃ₜ E :=
  (Homeomorph.prodAssoc X X E).trans (((Homeomorph.refl X).prodCongr c).trans c)

lemma double_apply (c : X × E ≃ₜ E) (x y : X) (e : E) : double c ((x, y), e) = c (x, c (y, e)) :=
  rfl

lemma shift_double (c : X × E ≃ₜ E) (G : BasedMap E E) :
    shift (double c) G = shift c (shift c G) := by
  refine ext_along (double c) fun ⟨x, y⟩ e => ?_
  obtain h | ⟨e', h⟩ := G.eq_infty_or e
  · rw [shift_infty h, double_apply, shift_infty (shift_infty h y)]
  · rw [shift_coe h, double_apply, double_apply, shift_coe (shift_coe h y)]

end BasedMap

end ComplementaryLemmas.EquivariantStems
