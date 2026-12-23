import Canon.FoamCategories.Kirby.DottedTemperleyLieb
import Canon.Lemmas.FoamCategories.Kirby.PolGraded
import Canon.Lemmas.FurtherNotions.AnnularCobordism.PolFaithful

/-!
# The linear structures of the dotted Temperley–Lieb category

A linear structure on `FoamCat.ShiftedDottedTL` gives, for every scalar, a family of endomorphisms
of degree zero that all morphisms respect. In the representation such a family multiplies the vector
of lowest weight, hence every vector, because dots take that vector to all others. The multiplier is
the same for all shifts of one parity, because morphisms of degree zero commute with the alternating
sum of the dots.

## Main results

* `Supplements.DottedLinear.exists_act_eq_smul`: such a family is a multiple of the identity.
* `Supplements.DottedLinear.exists_ringHom_of_linear`: every linear structure is the given one up
  to endomorphisms of the field.
-/

noncomputable section

namespace Supplements.DottedLinear

open CategoryTheory FoamCat FoamCat.DottedTL

section Ring

variable {k : Type} [CommRing k]

/-- The action of the morphisms between two shifted powers in the representation. -/
def act {t s : ℤ} {n m : ℕ} : (ShiftedDottedTL.obj k t n ⟶ ShiftedDottedTL.obj k s m) →ₗ[k]
    (pol k).obj (obj k n) →ₗ[k] (pol k).obj (obj k m) where
  toFun f := ((pol k).map f.1).hom
  map_add' f g := congrArg ModuleCat.Hom.hom ((pol k).map_add (f := f.1) (g := g.1))
  map_smul' c f := congrArg ModuleCat.Hom.hom ((pol k).map_smul c f.1)

/-- Composites act by composition. -/
theorem act_comp {t s u : ℤ} {n m p : ℕ} (f : ShiftedDottedTL.obj k t n ⟶ ShiftedDottedTL.obj k s m)
    (g : ShiftedDottedTL.obj k s m ⟶ ShiftedDottedTL.obj k u p) (F) :
    act (f ≫ g) F = act g (act f F) :=
  congrArg (fun h => h.hom F) ((pol k).map_comp f.1 g.1)

/-- The dot with `a` strands on its left and `b` on its right, lowering the shift by two. -/
def dotAt (t : ℤ) {n : ℕ} (a b : ℕ) (h : a + 1 + b = n) :
    ShiftedDottedTL.obj k (t + 2) n ⟶ ShiftedDottedTL.obj k t n :=
  ShiftedDottedTL.gen .dot a b h h (by simp [DottedTLGen.degree])

/-- The alternating sum of the dots on `n` strands. -/
def alt (t : ℤ) (n : ℕ) : ShiftedDottedTL.obj k (t + 2) n ⟶ ShiftedDottedTL.obj k t n :=
  ∑ i : Fin n, (-1 : k) ^ (i : ℕ) • dotAt t i (n - 1 - i) (by omega)

/-- The two parts of a vector by the state of its first strand, linearly. -/
def part (n : ℕ) (b : Bool) : (pol k).obj (obj k (n + 1)) →ₗ[k] (pol k).obj (obj k n) :=
  LinearMap.proj (φ := fun _ : Bool => (pol k).obj (obj k n)) b

/-- A vector is determined by its two parts. -/
theorem part_ext {n : ℕ} {F G : (pol k).obj (obj k (n + 1))} (h : ∀ b, part n b F = part n b G) :
    F = G := funext h

/-- A dot on the first strand raises it. -/
theorem part_dotAt_zero (t : ℤ) {n r : ℕ} (h : 0 + 1 + r = n + 1) (F : (pol k).obj (obj k (n + 1)))
    (b : Bool) : part n b (act (dotAt t 0 r h) F) = if b then part n false F else 0 :=
  slice_dot_zero r h h F b

/-- A dot on another strand acts on both parts. -/
theorem part_dotAt_succ (t : ℤ) {n a r : ℕ} (h : a + 1 + r = n) (h' : a + 1 + 1 + r = n + 1)
    (F : (pol k).obj (obj k (n + 1))) (b : Bool) :
    part n b (act (dotAt t (a + 1) r h') F) = act (dotAt t a r h) (part n b F) :=
  slice_gen_succ .dot a r h h h' h' F b

/-- The alternating sum of the dots in terms of that on one strand less. -/
theorem part_alt (t : ℤ) (n : ℕ) (F : (pol k).obj (obj k (n + 1))) (b : Bool) :
    part n b (act (alt t (n + 1)) F) =
      (if b then part n false F else 0) - act (alt t n) (part n b F) := by
  simp only [alt, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · exact (congrArg (· • _) (pow_zero (-1 : k))).trans
      ((one_smul k _).trans
        (part_dotAt_zero t (show 0 + 1 + (n + 1 - 1 - 0) = n + 1 by omega) F b))
  · refine Finset.sum_congr rfl fun i _ => ?_
    have key : ∀ r (_ : r = n - 1 - i) (h), part n b (act (dotAt t (i + 1) r h) F) =
        act (dotAt t i (n - 1 - i) (by omega)) (part n b F) := by
      rintro _ rfl h
      exact part_dotAt_succ t _ h F b
    refine (congrArg₂ (· • ·) (pow_succ (-1 : k) i) (key _ (by simp; omega) _)).trans ?_
    rw [mul_neg_one, neg_smul]

/-- A cup or a cap commutes with the alternating sum of the dots. -/
theorem gen_alt (t : ℤ) {g : DottedTLGen} (hg : g ≠ .dot) (a b : ℕ) {n m : ℕ}
    (hn : a + g.dom + b = n) (hm : a + g.cod + b = m) (F : (pol k).obj (obj k n)) :
    act (alt t m) ((pol k).map (gen g a b hn hm) F) =
      (pol k).map (gen g a b hn hm) (act (alt t n) F) := by
  induction a generalizing n m with
  | zero =>
    rcases g with _ | _ | _
    · exact absurd rfl hg
    · obtain rfl : b = n := by simp [DottedTLGen.dom] at hn; omega
      obtain rfl : m = b + 1 + 1 := by simp [DottedTLGen.cod] at hm; omega
      refine part_ext fun s => part_ext fun u => ?_
      have hc : ∀ (F : (pol k).obj (obj k b)) (s u : Bool), part b u (part (b + 1) s
        ((pol k).map (gen .cup 0 b hn hm) F)) = if s = u then 0 else F := slice_cup_zero b hn hm
      rw [part_alt, map_sub, part_alt, hc, hc]
      cases s <;> cases u <;> simp [hc]
    · obtain rfl : n = b + 1 + 1 := by simp [DottedTLGen.dom] at hn; omega
      obtain rfl : b = m := by simp [DottedTLGen.cod] at hm; omega
      have hc : ∀ F : (pol k).obj (obj k (b + 1 + 1)), (pol k).map (gen .cap 0 b hn hm) F =
        part b false (part (b + 1) true F) + part b true (part (b + 1) false F) :=
        pol_cap_zero b hn hm
      rw [hc, hc, part_alt, part_alt, map_add, map_sub, map_sub, part_alt, part_alt]
      simp
      abel
  | succ a ih =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hc : ∀ (F : (pol k).obj (obj k (n + 1))) (s : Bool), part m s
        ((pol k).map (gen g (a + 1) b hn hm) F) =
          (pol k).map (gen g a b (by omega) (by omega)) (part n s F) :=
      slice_gen_succ g a b _ _ hn hm
    refine part_ext fun s => ?_
    rw [hc, part_alt, part_alt, hc, hc, ih]
    cases s <;> simp

/-- The morphisms of degree zero commute with the alternating sum of the dots. -/
theorem act_alt {t s : ℤ} {n m : ℕ} (f : ShiftedDottedTL.obj k t n ⟶ ShiftedDottedTL.obj k s m) :
    t = s → ∀ F, act (alt t m) (act f F) = act f (act (alt t n) F) := by
  induction f using ShiftedDottedTL.hom_induction with
  | id t n => exact fun _ F => by simp [show act (𝟙 (ShiftedDottedTL.obj k t n)) = .id from
      congrArg ModuleCat.Hom.hom ((pol k).map_id (obj k n))]
  | zero t s n m => exact fun _ F => by simp
  | add t s n m f g hf hg => exact fun h F => by simp [hf h, hg h]
  | smul t s n m c f hf => exact fun h F => by simp [hf h]
  | gen t u s n n' m g a b hn hn' hd f hf =>
    intro h F
    by_cases hg : g = .dot
    · subst hg
      simp [ShiftedDottedTL.eq_zero_of_degree
        (Or.inr (by simp [DottedTLGen.degree] at hd; omega)) f]
    · have hu : u = s := by rcases g with _ | _ | _ <;> simp [DottedTLGen.degree] at hd hg <;> omega
      subst h hu
      rw [act_comp, act_comp, hf rfl]
      exact congrArg _ (gen_alt _ hg a b hn hn' F)

/-- The vector of lowest weight on `n` strands. -/
def bottom : ∀ n, (pol k).obj (obj k n)
  | 0 => (1 : k)
  | n + 1 => fun b => if b then 0 else bottom n

/-- In the vector of lowest weight no strand is raised. -/
theorem part_bottom (n : ℕ) (b : Bool) :
    part n b (bottom (k := k) (n + 1)) = if b then 0 else bottom n := rfl

/-- A scalar is determined by its multiple of the vector of lowest weight. -/
theorem smul_bottom_injective : ∀ n, Function.Injective fun c : k => c • bottom (k := k) n
  | 0 => fun c d h => by
    have h' : c * 1 = d * 1 := h
    simpa using h'
  | n + 1 => fun _ _ h => smul_bottom_injective n (congrArg (part n false) h)

/-- A morphism of degree zero multiplies the vector of lowest weight. -/
theorem exists_act_bottom {t : ℤ} {n : ℕ}
    (f : ShiftedDottedTL.obj k t n ⟶ ShiftedDottedTL.obj k t n) :
    ∃ c : k, act f (bottom n) = c • bottom n := by
  have h0 : ∀ n (x : Fin n → Bool), flat n (bottom (k := k) n) x ≠ 0 → Kirby.Pol.weight x = 0 := by
    intro n
    induction n with
    | zero => simp [Kirby.Pol.weight]
    | succ n ih =>
      intro x h
      rw [flat_succ] at h
      rw [← Fin.cons_self_tail x, weight_cons]
      cases hx : x 0 <;> rw [hx] at h
      · simpa using ih _ h
      · exact absurd (congrFun (map_zero (flat n)) _) h
  have h1 : ∀ n (F : (pol k).obj (obj k n)),
      (∀ x, flat n F x ≠ 0 → Kirby.Pol.weight x = 0) → ∃ c : k, F = c • bottom n := by
    intro n
    induction n with
    | zero =>
      intro F _
      let c : k := F
      exact ⟨c, (mul_one c).symm⟩
    | succ n ih =>
      intro F h
      obtain ⟨c, hc⟩ := ih (part n false F) fun x hx => by
        simpa [weight_cons] using h (Fin.cons false x) (by rwa [flat_succ])
      refine ⟨c, part_ext fun b => ?_⟩
      cases b
      · exact hc
      · refine (flat_bijective n).1 (funext fun x => ?_)
        rw [map_smul, part_bottom, if_pos rfl, smul_zero, map_zero]
        by_contra hx
        simpa [weight_cons] using h (Fin.cons true x) (by rwa [flat_succ])
  exact h1 n _ fun x hx => by
    have := ShiftedDottedTL.weight_of_flat_ne_zero f (bottom n) (-n)
      (fun y hy => by rw [h0 n y hy]; simp) x hx
    omega

/-- The dots take the vector of lowest weight to all vectors. -/
theorem eq_top_of_dots (n : ℕ) (S : Submodule k ((pol k).obj (obj k n))) (h₀ : bottom n ∈ S)
    (h : ∀ (a b : ℕ) (hab : a + 1 + b = n), ∀ F ∈ S, act (dotAt 0 a b hab) F ∈ S) : S = ⊤ := by
  induction n with
  | zero =>
    refine eq_top_iff.2 fun F _ => ?_
    let c : k := F
    rw [show F = c • bottom (k := k) 0 from (mul_one c).symm]
    exact S.smul_mem c h₀
  | succ n ih =>
    let low : (pol k).obj (obj k n) →ₗ[k] (pol k).obj (obj k (n + 1)) :=
      LinearMap.pi (φ := fun _ : Bool => (pol k).obj (obj k n)) fun b => if b then 0 else .id
    have hlow : ∀ F b, part n b (low F) = if b then 0 else F := fun F b => by cases b <;> rfl
    have hS : S.comap low = ⊤ := by
      refine ih _ ?_ fun a b hab F hF => ?_
      · refine (congrArg (· ∈ S) (part_ext fun c => ?_)).mp h₀
        rw [hlow, part_bottom]
      · refine (congrArg (· ∈ S) (part_ext fun c => ?_)).mp (h (a + 1) b (by omega) _ hF)
        rw [part_dotAt_succ 0 hab, hlow, hlow]
        cases c <;> simp
    have h1 : ∀ F, low F ∈ S := fun F => (hS ▸ Submodule.mem_top : F ∈ S.comap low)
    refine eq_top_iff.2 fun F _ => ?_
    refine (congrArg (· ∈ S) (part_ext fun c => ?_)).mp (S.add_mem
      (h 0 n (by omega) _ (h1 (part n true F))) (h1 (part n false F)))
    rw [map_add, part_dotAt_zero, hlow, hlow]
    cases c <;> simp

/-- A family of endomorphisms of degree zero that every morphism respects is a multiple of the
identity in the representation, by a scalar that depends on two parities. -/
theorem exists_act_eq_smul
    (z : ∀ (t : ℤ) (n : ℕ), ShiftedDottedTL.obj k t n ⟶ ShiftedDottedTL.obj k t n)
    (hz : ∀ {t s : ℤ} {n m : ℕ} (f : ShiftedDottedTL.obj k t n ⟶ ShiftedDottedTL.obj k s m),
      z t n ≫ f = f ≫ z s m) :
    ∃ μ : ℤ → ℕ → k, (∀ t n F, act (z t n) F = μ t n • F) ∧
      ∀ t n, μ (t + 2) n = μ t n ∧ μ t (n + 2) = μ t n := by
  choose μ hμ using fun t n => exists_act_bottom (z t n)
  have hzf : ∀ {t s : ℤ} {n m : ℕ} (f : ShiftedDottedTL.obj k t n ⟶ ShiftedDottedTL.obj k s m) F,
      act (z s m) (act f F) = act f (act (z t n) F) := fun f F => by
    rw [← act_comp, ← act_comp, hz]
  have h1 : ∀ t n, μ (t + 2) (n + 1) = μ t (n + 1) := fun t n => by
    have h := hzf (alt t (n + 1)) (bottom (n + 1))
    rw [← act_alt _ rfl, hμ, hμ, map_smul, map_smul] at h
    have h' := congrArg (part n true) h
    rw [map_smul, map_smul, part_alt] at h'
    exact (smul_bottom_injective n (by simpa [part_bottom] using h')).symm
  have h2 : ∀ t n F, act (z t n) F = μ t n • F := by
    rintro t (_ | n) F
    · let c : k := F
      rw [show F = c • bottom (k := k) 0 from (mul_one c).symm, map_smul, hμ, smul_comm]
    have hs : ∀ j : ℕ, μ (t + 2 * j) (n + 1) = μ t (n + 1) := fun j => by
      induction j with
      | zero => simp
      | succ j ih => rw [← ih, ← h1 (t + 2 * j)]; congr 1; push_cast; ring
    let S : Submodule k ((pol k).obj (obj k (n + 1))) := ⨅ (s : ℤ) (_ : ∃ j : ℕ, s = t + 2 * j),
      LinearMap.eqLocus (act (z s (n + 1))) (μ t (n + 1) • LinearMap.id)
    have hS : ∀ G, G ∈ S ↔ ∀ s : ℤ, (∃ j : ℕ, s = t + 2 * j) →
        act (z s (n + 1)) G = μ t (n + 1) • G := fun G => by simp [S, Submodule.mem_iInf]
    refine (hS F).1 ((eq_top_of_dots _ S ((hS _).2 ?_) fun a b hab G hG => (hS _).2 ?_) ▸
      Submodule.mem_top) t ⟨0, by simp⟩
    · rintro _ ⟨j, rfl⟩
      rw [hμ, hs]
    · rintro _ ⟨j, rfl⟩
      refine (hzf (dotAt (t + 2 * j) a b hab) G).trans ?_
      rw [(hS G).1 hG _ ⟨j + 1, by push_cast; ring⟩, map_smul]
      rfl
  have h3 : ∀ t n, μ t (n + 2) = μ t n := fun t n => by
    have hn : 0 + DottedTLGen.cup.dom + n = n := by simp [DottedTLGen.dom]
    have hm : 0 + DottedTLGen.cup.cod + n = n + 2 := by simp [DottedTLGen.cod]; omega
    let u : ShiftedDottedTL.obj k t n ⟶ ShiftedDottedTL.obj k t (n + 2) :=
      ShiftedDottedTL.gen .cup 0 n hn hm (sub_self t).symm
    have h := hzf u (bottom n)
    rw [hμ, map_smul, h2] at h
    have hc : part n false (part (n + 1) true (act u (bottom n))) = bottom n :=
      slice_cup_zero n hn hm _ true false
    have h' := congrArg (fun F => part n false (part (n + 1) true F)) h
    simp only [map_smul, hc] at h'
    exact smul_bottom_injective n h'
  exact ⟨μ, h2, fun t n => ⟨by rw [← h3, h1, h3], h3 t n⟩⟩

end Ring

/-- **Every linear structure on the category is the given one up to endomorphisms of the field**,
which depend on the parities of the shift and of the number of strands alone. -/
theorem exists_ringHom_of_linear (k : Type) [Field k] [CharZero k]
    (L : Linear k (ShiftedDottedTL k)) :
    ∃ φ : ℤ → ℕ → k →+* k, (∀ t n, φ (t + 2) n = φ t n ∧ φ t (n + 2) = φ t n) ∧
      ∀ {t s : ℤ} {n m : ℕ} (c : k)
        (f : ShiftedDottedTL.obj k t n ⟶ ShiftedDottedTL.obj k s m),
        (L.homModule _ _).smul c f = φ t n c • f := by
  have hl : ∀ (c : k) {X Y : ShiftedDottedTL k} (f : X ⟶ Y),
      (L.homModule _ _).smul c (𝟙 X) ≫ f = (L.homModule _ _).smul c f := fun c X Y f =>
    (L.smul_comp X X Y c (𝟙 X) f).trans (congrArg _ (Category.id_comp f))
  have hr : ∀ (c : k) {X Y : ShiftedDottedTL k} (f : X ⟶ Y),
      f ≫ (L.homModule _ _).smul c (𝟙 Y) = (L.homModule _ _).smul c f := fun c X Y f =>
    (L.comp_smul X Y Y f c (𝟙 Y)).trans (congrArg _ (Category.comp_id f))
  let z (c : k) (t : ℤ) (n : ℕ) : ShiftedDottedTL.obj k t n ⟶ ShiftedDottedTL.obj k t n :=
    (L.homModule _ _).smul c (𝟙 _)
  choose μ hμ hp using fun c => exists_act_eq_smul (z c) fun f => (hl c f).trans (hr c f).symm
  have hz : ∀ c {t s : ℤ} {n m : ℕ} (f : ShiftedDottedTL.obj k t n ⟶ ShiftedDottedTL.obj k s m),
      (L.homModule _ _).smul c f = μ c t n • f := fun c t s n m f => (hl c f).symm.trans <|
    Subtype.ext <| (pol k).map_injective <| ModuleCat.hom_ext <| LinearMap.ext fun F => by
      refine (act_comp (z c t n) f F).trans ?_
      rw [hμ, map_smul]
      exact (LinearMap.congr_fun (map_smul act (μ c t n) f) F).symm
  have hi : ∀ t n, Function.Injective fun c : k => c • 𝟙 (ShiftedDottedTL.obj k t n) :=
    fun t n a b h => smul_bottom_injective n <| by
      have h1 : act (𝟙 (ShiftedDottedTL.obj k t n)) (bottom n) = bottom n :=
        congrArg (fun f => f.hom (bottom n)) ((pol k).map_id (obj k n))
      have h' := congrArg (fun f => act f (bottom n)) h
      simpa only [map_smul, LinearMap.smul_apply, h1] using h'
  refine ⟨fun t n =>
    { toFun := fun c => μ c t n
      map_one' := hi t n ((hz 1 _).symm.trans ?_)
      map_mul' := fun a b => hi t n ((hz (a * b) _).symm.trans ?_)
      map_zero' := hi t n ((hz 0 _).symm.trans ?_)
      map_add' := fun a b => hi t n ((hz (a + b) _).symm.trans ?_) },
    fun t n => ⟨RingHom.ext fun c => (hp c t n).1, RingHom.ext fun c => (hp c t n).2⟩,
    fun c f => hz c f⟩
  · exact ((L.homModule _ _).one_smul _).trans (one_smul k _).symm
  · exact ((L.homModule _ _).mul_smul a b _).trans ((congrArg _ (hz b _)).trans
      ((hz a _).trans (smul_smul _ _ _)))
  · exact ((L.homModule _ _).zero_smul _).trans (zero_smul k _).symm
  · exact ((L.homModule _ _).add_smul a b _).trans ((congrArg₂ (· + ·) (hz a _) (hz b _)).trans
      (add_smul _ _ _).symm)

end Supplements.DottedLinear

end
