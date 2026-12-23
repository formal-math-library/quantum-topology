/-
Framings of a product of two linear maps and their relative signs.
-/
import Canon.InstantonFloer.Orientation
import Canon.Lemmas.FloerApplications.Signs.Product.RelativeSign

/-!
# Products of framings

A framing of `D` and one of `D'` give one of the map `(u, v) ↦ (D u, D' v)`: the unknowns and
equations of the first, followed by those of the second.  Relative signs multiply, up to moving
the places that bring the first two borders to one level past the second ones.

## Main definitions

* `FarFloer.Signs.productBorder`: the product of two borders.
* `FarFloer.Signs.productForms`: the forms that read one of the two parts.

## Main results

* `FarFloer.Signs.carryBorder_append`, `FarFloer.Signs.carryBorder_ofComplex`: joined borders are
  carried one by one, complex borders to complex borders.
* `FarFloer.Signs.isFraming_productBorder`: products of framings are framings.
* `FarFloer.Signs.relSign_productBorder`: relative signs multiply.
-/

open Set SingularInstanton

noncomputable section

namespace FarFloer.Signs

variable {U T U' T' : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  [AddCommGroup U'] [Module ℝ U'] [AddCommGroup T'] [Module ℝ T']

omit [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] [AddCommGroup U'] [Module ℝ U']
  [AddCommGroup T'] [Module ℝ T'] in
/-- Joined borders are carried one by one. -/
theorem carryBorder_append (j : T → T') (r : U' → U) (b a : Border U T) :
    carryBorder j r (b.append a) = (carryBorder j r b).append (carryBorder j r a) := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨m', n', ψ', Q', M'⟩ := a
  have h : (fun k => j (Fin.append ψ ψ' k)) = Fin.append (fun k => j (ψ k)) fun k => j (ψ' k) := by
    funext k
    induction k using Fin.addCases <;> simp
  show (⟨m + m', n + n', fun k => j (Fin.append ψ ψ' k), _, _⟩ : Border U' T') = _
  rw [h]
  rfl

omit [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] [AddCommGroup U'] [Module ℝ U']
  [AddCommGroup T'] [Module ℝ T'] in
/-- The real border of a complex border is carried to one, by maps that respect the complex
structures of the right-hand sides. -/
theorem carryBorder_ofComplex (j : T → T') (r : U' → U) {JT : T → T} {JT' : T' → T'}
    (h : ∀ f, j (JT f) = JT' (j f)) (m n : ℕ) (ψ : Fin m → T) (Q : U → Fin n → ℂ)
    (M : Matrix (Fin n) (Fin m) ℂ) :
    carryBorder j r (Border.ofComplex JT m n ψ Q M) =
      Border.ofComplex JT' m n (fun k => j (ψ k)) (fun u => Q (r u)) M := by
  have h1 : (fun k : Fin (m * 2) =>
      j (if (k.modNat : ℕ) = 0 then ψ k.divNat else JT (ψ k.divNat))) = fun k =>
        if (k.modNat : ℕ) = 0 then j (ψ k.divNat) else JT' (j (ψ k.divNat)) := by
    funext k
    split_ifs
    exacts [rfl, h _]
  show (⟨m * 2, n * 2, fun k => j (if (k.modNat : ℕ) = 0 then ψ k.divNat else JT (ψ k.divNat)),
    _, _⟩ : Border U' T') = _
  rw [h1]
  rfl

/-- The forms on pairs that read one of the two parts. -/
def productForms (Q0 : Set (U → ℝ)) (Q0' : Set (U' → ℝ)) : Set (U × U' → ℝ) :=
  (fun l x => l x.1) '' Q0 ∪ (fun l x => l x.2) '' Q0'

/-- The *product* of two borders: the first, followed by the second. -/
def productBorder (b : Border U T) (b' : Border U' T') : Border (U × U') (T × T') :=
  (carryBorder (LinearMap.inl ℝ T T') Prod.fst b).append
    (carryBorder (LinearMap.inr ℝ T T') Prod.snd b')

variable {D : U → T} {D' : U' → T'} {Q0 : Set (U → ℝ)} {Q0' : Set (U' → ℝ)}

omit [AddCommGroup U] [Module ℝ U] [AddCommGroup U'] [Module ℝ U'] in
/-- The extended equation of a product is the pair of the extended equations. -/
theorem extend_productBorder_iff (b : Border U T) (b' : Border U' T') (x : U × U')
    (p : Fin (b.m + b'.m) → ℝ) (w : T × T') (y : Fin (b.n + b'.n) → ℝ) :
    Border.extend (Prod.map D D') (productBorder b b').ψ (productBorder b b').Q
        (productBorder b b').M (x, p) = (w, y) ↔
      Border.extend D b.ψ b.Q b.M (x.1, fun k => p (Fin.castAdd _ k)) =
          (w.1, fun k => y (Fin.castAdd _ k)) ∧
        Border.extend D' b'.ψ b'.Q b'.M (x.2, fun k => p (Fin.natAdd _ k)) =
          (w.2, fun k => y (Fin.natAdd _ k)) := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨m', n', ψ', Q', M'⟩ := b'
  change Fin (m + m') → ℝ at p
  change Fin (n + n') → ℝ at y
  show (Prod.map D D' x + ∑ k, p k • (Fin.append (fun k => LinearMap.inl ℝ T T' (ψ k))
        (fun k => LinearMap.inr ℝ T T' (ψ' k)) : Fin (m + m') → T × T') k,
      (Fin.append (Q x.1) (Q' x.2) : Fin (n + n') → ℝ) +
        (Matrix.of fun i j => Fin.addCases (fun i₁ => Fin.addCases (M i₁) 0 j)
          (fun i₂ => Fin.addCases 0 (M' i₂) j) i).mulVec p) = (w, y) ↔
    (D x.1 + ∑ k, p (Fin.castAdd m' k) • ψ k, Q x.1 + M.mulVec fun k => p (Fin.castAdd m' k)) =
        (w.1, fun k => y (Fin.castAdd n' k)) ∧
      (D' x.2 + ∑ k, p (Fin.natAdd m k) • ψ' k, Q' x.2 + M'.mulVec fun k => p (Fin.natAdd m k)) =
        (w.2, fun k => y (Fin.natAdd n k))
  have h1 : Prod.map D D' x + ∑ k, p k • (Fin.append (fun k => LinearMap.inl ℝ T T' (ψ k))
        (fun k => LinearMap.inr ℝ T T' (ψ' k)) : Fin (m + m') → T × T') k =
      (D x.1 + ∑ k, p (Fin.castAdd m' k) • ψ k, D' x.2 + ∑ k, p (Fin.natAdd m k) • ψ' k) := by
    rw [Fin.sum_univ_add]
    refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum]
  have h2 : (Fin.append (Q x.1) (Q' x.2) : Fin (n + n') → ℝ) +
        (Matrix.of fun i j => Fin.addCases (fun i₁ => Fin.addCases (M i₁) 0 j)
          (fun i₂ => Fin.addCases 0 (M' i₂) j) i).mulVec p =
      Fin.append (Q x.1 + M.mulVec fun k => p (Fin.castAdd m' k))
        (Q' x.2 + M'.mulVec fun k => p (Fin.natAdd m k)) := by
    funext k
    induction k using Fin.addCases <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
  have h3 : ∀ (a : Fin n → ℝ) (a' : Fin n' → ℝ), Fin.append a a' = y ↔
      a = (fun k => y (Fin.castAdd n' k)) ∧ a' = fun k => y (Fin.natAdd n k) := fun a a' => by
    constructor
    · rintro rfl
      exact ⟨funext fun k => by simp, funext fun k => by simp⟩
    · rintro ⟨rfl, rfl⟩
      funext k
      induction k using Fin.addCases <;> simp
  rw [h1, h2, Prod.mk.injEq, h3, Prod.mk.injEq, Prod.mk.injEq, Prod.ext_iff]
  tauto

section

variable {U0 : Set U} {T0 : Set T} {U0' : Set U'} {T0' : Set T'}

/-- The extended equation of a product has one solution. -/
theorem existsUnique_productBorder {b : Border U T} {b' : Border U' T'}
    (hb : b.IsFraming D U0 T0 Q0) (hb' : b'.IsFraming D' U0' T0' Q0') {w : T × T'}
    (hw : w ∈ T0 ×ˢ T0') (y : Fin (b.n + b'.n) → ℝ) :
    ∃! x : (U × U') × (Fin (b.m + b'.m) → ℝ), x.1 ∈ U0 ×ˢ U0' ∧
      Border.extend (Prod.map D D') (productBorder b b').ψ (productBorder b b').Q
        (productBorder b b').M x = (w, y) := by
  obtain ⟨x, ⟨hx, hx'⟩, hu⟩ := hb.2.2.2.2 w.1 hw.1 fun k => y (Fin.castAdd _ k)
  obtain ⟨z, ⟨hz, hz'⟩, hv⟩ := hb'.2.2.2.2 w.2 hw.2 fun k => y (Fin.natAdd _ k)
  refine ⟨((x.1, z.1), Fin.append x.2 z.2), ⟨⟨hx, hz⟩,
    (extend_productBorder_iff b b' _ _ w y).2 ⟨?_, ?_⟩⟩, ?_⟩
  · simpa only [Fin.append_left] using hx'
  · simpa only [Fin.append_right] using hz'
  · rintro ⟨⟨u, v⟩, p⟩ ⟨⟨hu0, hv0⟩, he⟩
    obtain ⟨h1, h2⟩ := (extend_productBorder_iff b b' _ _ w y).1 he
    have e1 := hu _ ⟨hu0, h1⟩
    have e2 := hv _ ⟨hv0, h2⟩
    refine Prod.ext (Prod.ext (congrArg Prod.fst e1 :) (congrArg Prod.fst e2 :)) ?_
    funext k
    induction k using Fin.addCases with
    | left k => simpa using congrFun (congrArg Prod.snd e1 :) k
    | right k => simpa using congrFun (congrArg Prod.snd e2 :) k

/-- The solution of the extended equation of a product is the pair of the solutions. -/
theorem solve_productBorder {b : Border U T} {b' : Border U' T'} (hb : b.IsFraming D U0 T0 Q0)
    (hb' : b'.IsFraming D' U0' T0' Q0') {w : T × T'} (hw : w ∈ T0 ×ˢ T0')
    (y : Fin (b.n + b'.n) → ℝ) :
    Border.solve (Prod.map D D') (U0 ×ˢ U0') (productBorder b b').ψ (productBorder b b').Q
        (productBorder b b').M (w, y) =
      let x := Border.solve D U0 b.ψ b.Q b.M (w.1, fun k => y (Fin.castAdd _ k))
      let x' := Border.solve D' U0' b'.ψ b'.Q b'.M (w.2, fun k => y (Fin.natAdd _ k))
      ((x.1, x'.1), Fin.append x.2 x'.2) := by
  have hx := Border.solve_spec (hb.2.2.2.2 w.1 hw.1 fun k => y (Fin.castAdd _ k)).exists
  have hz := Border.solve_spec (hb'.2.2.2.2 w.2 hw.2 fun k => y (Fin.natAdd _ k)).exists
  refine Border.solve_eq (existsUnique_productBorder hb hb' hw y) ⟨⟨hx.1, hz.1⟩,
    (extend_productBorder_iff b b' _ _ w y).2 ⟨?_, ?_⟩⟩
  · simpa only [Fin.append_left] using hx.2
  · simpa only [Fin.append_right] using hz.2

/-- **Products of framings** are framings. -/
theorem isFraming_productBorder {b : Border U T} {b' : Border U' T'} (h0 : 0 ∈ T0) (h0' : 0 ∈ T0')
    (hb : b.IsFraming D U0 T0 Q0) (hb' : b'.IsFraming D' U0' T0' Q0') :
    (productBorder b b').IsFraming (Prod.map D D') (U0 ×ˢ U0') (T0 ×ˢ T0')
      (productForms Q0 Q0') := by
  refine ⟨fun k => ?_, fun k => ?_, fun u hu v hv => ?_, fun c u hu => ?_,
    fun w hw y => existsUnique_productBorder hb hb' hw y⟩
  · change Fin (b.m + b'.m) at k
    show (Fin.append (fun k => LinearMap.inl ℝ T T' (b.ψ k))
      (fun k => LinearMap.inr ℝ T T' (b'.ψ k)) : Fin (b.m + b'.m) → T × T') k ∈ T0 ×ˢ T0'
    induction k using Fin.addCases with
    | left k => exact (Fin.append_left _ _ k).symm ▸ ⟨hb.1 k, h0'⟩
    | right k => exact (Fin.append_right _ _ k).symm ▸ ⟨h0, hb'.1 k⟩
  · change Fin (b.n + b'.n) at k
    show (fun x : U × U' => (Fin.append (b.Q x.1) (b'.Q x.2) : Fin (b.n + b'.n) → ℝ) k) ∈ _
    induction k using Fin.addCases with
    | left k => exact Or.inl ⟨_, hb.2.1 k, funext fun x => (Fin.append_left _ _ k).symm⟩
    | right k => exact Or.inr ⟨_, hb'.2.1 k, funext fun x => (Fin.append_right _ _ k).symm⟩
  · show Fin.append (b.Q (u.1 + v.1)) (b'.Q (u.2 + v.2)) =
      Fin.append (b.Q u.1) (b'.Q u.2) + Fin.append (b.Q v.1) (b'.Q v.2)
    rw [hb.2.2.1 _ hu.1 _ hv.1, hb'.2.2.1 _ hu.2 _ hv.2]
    funext k
    induction k using Fin.addCases <;> simp
  · show Fin.append (b.Q (c • u.1)) (b'.Q (c • u.2)) = c • Fin.append (b.Q u.1) (b'.Q u.2)
    rw [hb.2.2.2.1 c _ hu.1, hb'.2.2.2.1 c _ hu.2]
    funext k
    induction k using Fin.addCases <;> simp

end

variable {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {U0' : Submodule ℝ U'} {T0' : Submodule ℝ T'}

/-- A product of linear maps is linear on the product. -/
theorem isLinearMap_prodMap (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hD' : IsLinearMap ℝ fun u : U0' => D' u) :
    IsLinearMap ℝ fun x : (U0.prod U0' : Submodule ℝ (U × U')) => Prod.map D D' x :=
  ⟨fun x y => Prod.ext (hD.map_add ⟨_, x.2.1⟩ ⟨_, y.2.1⟩) (hD'.map_add ⟨_, x.2.2⟩ ⟨_, y.2.2⟩),
    fun c x => Prod.ext (hD.map_smul c ⟨_, x.2.1⟩) (hD'.map_smul c ⟨_, x.2.2⟩)⟩

/-- **Relative signs multiply**, up to moving the places that are added to the first borders past
the second ones. -/
theorem relSign_productBorder (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hD' : IsLinearMap ℝ fun u : U0' => D' u) {f g : Border U T} {f' g' : Border U' T'}
    (hf : f.IsFraming D U0 T0 Q0) (hg : g.IsFraming D U0 T0 Q0)
    (hf' : f'.IsFraming D' U0' T0' Q0') (hg' : g'.IsFraming D' U0' T0' Q0') :
    relSign (Prod.map D D') (U0.prod U0' : Submodule ℝ (U × U'))
        (T0.prod T0' : Submodule ℝ (T × T')) (productForms Q0 Q0') (productBorder f f')
        (productBorder g g') =
      (-1) ^ ((f.m + g.m) * (f'.m + f'.n)) * relSign D (U0 : Set U) T0 Q0 f g *
        relSign D' (U0' : Set U') T0' Q0' f' g' := by
  have hE := isLinearMap_prodMap hD hD'
  have key : ∀ {b : Border U T} {b' : Border U' T'}, b.IsFraming D U0 T0 Q0 →
      b'.IsFraming D' U0' T0' Q0' → (productBorder b b').IsFraming (Prod.map D D')
        (U0.prod U0' : Submodule ℝ (U × U')) (T0.prod T0' : Submodule ℝ (T × T'))
        (productForms Q0 Q0') := fun hb hb' =>
    isFraming_productBorder T0.zero_mem T0'.zero_mem hb hb'
  have h1 := key hf hf'
  have h2 := key hg hf'
  have h3 := key hg hg'
  have hz : ∀ {b : Border U T}, b.IsFraming D U0 T0 Q0 → b.Q 0 = 0 := fun hb =>
    hb.Q_zero U0.zero_mem
  have hz' : ∀ {b : Border U' T'}, b.IsFraming D' U0' T0' Q0' → b.Q 0 = 0 := fun hb =>
    hb.Q_zero U0'.zero_mem
  rw [← FloerAnalysis.Orientation.relSign_trans hE h1 h2 h3]
  congr 1
  · exact relSign_carryBorder_append (i := fun u => (u, 0)) hD hE (fun u hu => ⟨hu, U0'.zero_mem⟩)
      (fun u hu => Prod.ext rfl hD'.map_zero) (fun u _ => rfl) (fun u _ => hz' hf')
      (fun w hw => ⟨hw, T0'.zero_mem⟩) hf hg h1 h2
  · exact relSign_append_carryBorder (i := fun u => (0, u)) hD' hE (fun u hu => ⟨U0.zero_mem, hu⟩)
      (fun u hu => Prod.ext hD.map_zero rfl) (fun u _ => rfl) (fun u _ => hz hg)
      (fun w hw => ⟨T0.zero_mem, hw⟩) hf' hg' h2 h3

end FarFloer.Signs

end
