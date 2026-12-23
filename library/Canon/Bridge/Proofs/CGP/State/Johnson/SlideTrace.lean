import Canon.Bridge.Proofs.CGP.State.Johnson.Component
import Canon.Bridge.Proofs.CGP.State.Johnson.Slide
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LevelValueTurned

/-!
# An eigenvector coupon along a connected colour

A closed drawing is cut at a line, and a form pairs the two halves. Where the label `δ` fills a
connected set and a coupon is an eigenvector of an endomorphism at one of its ends of that label,
the endomorphism put at any end of that label multiplies the pairing by the eigenvalue.

## Main results

* `Canon.SlicedTangle.exists_insert_const`
* `Canon.SlicedTangle.insert_eq_smul`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set

namespace Canon.SlicedTangle

open Skein
open scoped Classical

universe v u w w' x

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {κ : Type w}
  {F : κ → C} (f g : ∀ c, F c ⟶ F c)

/-- Endomorphisms put at one end compose. -/
lemma lineInsert_comp : ∀ (s : List (TangleEnd κ)) (i : ℕ),
    lineInsert f s i ≫ lineInsert g s i =
      match s[i]? with
      | some (_, true) => lineInsert (fun c => f c ≫ g c) s i
      | some (_, false) => lineInsert (fun c => g c ≫ f c) s i
      | none => 𝟙 _
  | [], _ => Category.comp_id _
  | (c, true) :: s, 0 => by
    show (f c ⊗ₘ 𝟙 _) ≫ (g c ⊗ₘ 𝟙 _) = (f c ≫ g c) ⊗ₘ 𝟙 _
    rw [tensorHom_comp_tensorHom, Category.comp_id]
  | (c, false) :: s, 0 => by
    show ((f c)ᘁ ⊗ₘ 𝟙 _) ≫ ((g c)ᘁ ⊗ₘ 𝟙 _) = (g c ≫ f c)ᘁ ⊗ₘ 𝟙 _
    rw [tensorHom_comp_tensorHom, Category.comp_id, comp_rightAdjointMate]
  | a :: s, i + 1 => by
    show (𝟙 _ ⊗ₘ lineInsert f s i) ≫ (𝟙 _ ⊗ₘ lineInsert g s i) = _
    rw [tensorHom_comp_tensorHom, Category.comp_id, lineInsert_comp s i]
    simp only [List.getElem?_cons_succ]
    rcases h : s[i]? with _ | ⟨c, b⟩
    · exact id_tensorHom_id _ _
    · cases b <;> rfl

/-- The identity put at an end. -/
lemma lineInsert_id : ∀ (s : List (TangleEnd κ)) (i : ℕ),
    lineInsert (fun c => 𝟙 (F c)) s i = 𝟙 (endsObject F s)
  | [], _ => rfl
  | (_, true) :: s, 0 => id_tensorHom_id _ _
  | (_, false) :: s, 0 => by
    show rightAdjointMate (𝟙 (F _)) ⊗ₘ 𝟙 _ = _
    rw [rightAdjointMate_id]
    exact id_tensorHom_id _ _
  | a :: s, i + 1 => by
    show 𝟙 _ ⊗ₘ lineInsert _ s i = _
    rw [lineInsert_id s i]
    exact id_tensorHom_id _ _

/-- An endomorphism at an end with its inverse. -/
lemma lineInsert_inv (h : ∀ c, f c ≫ g c = 𝟙 _) (h' : ∀ c, g c ≫ f c = 𝟙 _)
    (s : List (TangleEnd κ)) (i : ℕ) :
    lineInsert f s i ≫ lineInsert g s i = 𝟙 (endsObject F s) := by
  rw [lineInsert_comp]
  rcases hi : s[i]? with _ | ⟨c, b⟩
  · rfl
  · cases b <;> simp only [h, h', lineInsert_id]

variable [BraidedCategory C] [RibbonCategory C]
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))
  (δ : κ) {α : Type x} (x₀ : α)

/-- The choices on the topmost line of a word. -/
lemma top_slideChain : ∀ {s t : List (TangleEnd κ)} (w : List (Slice κ Coupon))
    (h : IsPath s w t) (Λ : (endsObject F s ⟶ endsObject F t) → α),
    ColourSplit.top (lineBits δ x₀ s (bottomValues f G w h Λ)) (slideChain f G δ x₀ w h Λ) =
      lineBits δ x₀ t fun i => Λ (evalPath F G w h ≫ lineInsert f t i)
  | s, t, [], h, Λ => by
    obtain rfl : s = t := h
    refine lineBits_congr δ x₀ s fun i _ => ?_
    simp [bottomValues, evalPath]
  | _, t, x :: w, h, Λ => by
    obtain ⟨rfl, h'⟩ := h
    refine (top_slideChain (s := x.tgt) w h' _).trans (lineBits_congr δ x₀ t fun i _ => ?_)
    simp [evalPath]

variable {P : Skein.SpacePicture κ Coupon} {d : SlicedTangle κ Coupon [] []}
  {u₀ : List (TangleEnd κ)} {p₀ q₀ : List (Slice κ Coupon)}

/-- **Choices at a cut.** A cyclic pairing of the two halves of a closed drawing, with the
endomorphism at an end of a connected label, has at every end of the label the same choice. -/
theorem exists_insert_const (hd : IsDrawing P d)
    (huniq : ∀ p ∈ P.ribbons, ∀ p' ∈ P.ribbons, p.framed.proj = p'.framed.proj →
      p.colour = δ → p'.colour = δ)
    (hconn : IsPreconnected (colourSet P {δ}))
    (hp₀ : IsPath [] p₀ u₀) (hq₀ : IsPath u₀ q₀ []) (e : d.slices = p₀ ++ q₀)
    (T : (endsObject F [] ⟶ endsObject F u₀) → (endsObject F u₀ ⟶ endsObject F []) → α)
    (hT : ∀ a b (h : endsObject F u₀ ⟶ endsObject F u₀), T (a ≫ h) b = T a (h ≫ b)) :
    ∃ b : Bool,
      (∀ {u : List (TangleEnd κ)} {p p' : List (Slice κ Coupon)}, p₀ = p ++ p' →
        ∀ (hp : IsPath [] p u) (hp' : IsPath u p' u₀) (i : ℕ) (hi : i < u.length), u[i].1 = δ →
          decide (T (evalPath F G p hp ≫ lineInsert f u i ≫ evalPath F G p' hp')
            (evalPath F G q₀ hq₀) = x₀) = b) ∧
      ∀ {u : List (TangleEnd κ)} {q q' : List (Slice κ Coupon)}, q₀ = q ++ q' →
        ∀ (hq : IsPath u₀ q u) (hq' : IsPath u q' []) (i : ℕ) (hi : i < u.length), u[i].1 = δ →
          decide (T (evalPath F G p₀ hp₀)
            (evalPath F G q hq ≫ lineInsert f u i ≫ evalPath F G q' hq') = x₀) = b := by
  set Λ₁ := fun g => T g (evalPath F G q₀ hq₀)
  set Λ₂ := fun g => T (evalPath F G p₀ hp₀) g
  have h₁ : ColourSplit.IsChain [] p₀ (slideChain f G δ x₀ p₀ hp₀ Λ₁) :=
    isChain_slideChain f G δ x₀ p₀ hp₀ Λ₁
  have h₂ := isChain_slideChain f G δ x₀ q₀ hq₀ Λ₂
  have htop : ColourSplit.top [] (slideChain f G δ x₀ p₀ hp₀ Λ₁) =
      lineBits δ x₀ u₀ (bottomValues f G q₀ hq₀ Λ₂) :=
    (top_slideChain f G δ x₀ p₀ hp₀ Λ₁).trans (lineBits_congr δ x₀ u₀ fun i _ => hT _ _ _)
  have hchain := h₁.append (htop ▸ h₂)
  have hmem : ∀ {w w' : List (Slice κ Coupon)} {U V : List (List Bool)},
      U ∈ ColourSplit.chains δ w → V ∈ ColourSplit.chains δ w' →
        U ++ V ∈ ColourSplit.chains δ (w ++ w') := by
    intro w
    induction w with
    | nil => exact fun hU hV => (Finset.mem_singleton.1 hU) ▸ hV
    | cons x w ih =>
      intro w' U V hU hV
      obtain ⟨⟨A, B⟩, hAB, rfl⟩ := Finset.mem_image.1 hU
      exact Finset.mem_image.2 ⟨(A, B ++ V), Finset.mem_product.2
        ⟨(Finset.mem_product.1 hAB).1, ih (Finset.mem_product.1 hAB).2 hV⟩, rfl⟩
  obtain ⟨b, hb⟩ := hd.exists_eq_constChain_of_isPreconnected huniq hconn
    (Us := slideChain f G δ x₀ p₀ hp₀ Λ₁ ++ slideChain f G δ x₀ q₀ hq₀ Λ₂)
    (e ▸ hmem (slideChain_mem f G δ x₀ _ _ _) (slideChain_mem f G δ x₀ _ _ _)) (e ▸ hchain)
  rw [e, ColourSplit.constChain, List.map_append] at hb
  obtain ⟨hb₁, hb₂⟩ := List.append_inj hb (by
    rw [h₁.length_eq, List.length_map])
  have key₁ : ∀ {u : List (TangleEnd κ)} {p p' : List (Slice κ Coupon)}, p₀ = p ++ p' →
      ∀ (hp : IsPath [] p u) (hp' : IsPath u p' u₀) (i : ℕ) (hi : i < u.length), u[i].1 = δ →
        decide (T (evalPath F G p hp ≫ lineInsert f u i ≫ evalPath F G p' hp')
          (evalPath F G q₀ hq₀) = x₀) = b := by
    intro u p p' hpp hp hp' i hi hδ
    rcases p with _ | ⟨y, p⟩
    · obtain rfl : [] = u := hp
      simp at hi
    · exact slideChain_eq_constChain f G δ x₀ hp₀ Λ₁ hb₁ hpp (by simp) hp hp' i hi hδ
  refine ⟨b, key₁, fun {u q q'} hqq hq hq' i hi hδ => ?_⟩
  rcases q with _ | ⟨y, q⟩
  · obtain rfl : u₀ = u := hq
    obtain rfl : q₀ = q' := hqq
    have := key₁ (List.append_nil p₀).symm hp₀ rfl i hi hδ
    rw [show lineInsert f u₀ i ≫ evalPath F G [] rfl = lineInsert f u₀ i by simp [evalPath],
      hT] at this
    convert this using 4
    simp [evalPath]
  · exact slideChain_eq_constChain f G δ x₀ hq₀ Λ₂ hb₂ hqq (by simp) hq hq' i hi hδ

section Linear

variable {k : Type*} [CommRing k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The eigenvector equation of a coupon at one of its places. -/
def IsEigenAt (a : CouponLabel κ Coupon) (μ : k) : a.Port → Prop
  | .inl j => lineInsert f a.bottom j ≫ G a.box = μ • G a.box
  | .inr j => G a.box ≫ lineInsert f a.top j = μ • G a.box

/-- **An eigenvector coupon along a connected colour.** The endomorphism at any end of the label
multiplies a cyclic bilinear pairing of the two halves by the eigenvalue. -/
theorem insert_eq_smul (hd : IsDrawing P d)
    (huniq : ∀ p ∈ P.ribbons, ∀ p' ∈ P.ribbons, p.framed.proj = p'.framed.proj →
      p.colour = δ → p'.colour = δ)
    (hconn : IsPreconnected (colourSet P {δ}))
    (hp₀ : IsPath [] p₀ u₀) (hq₀ : IsPath u₀ q₀ []) (e : d.slices = p₀ ++ q₀)
    (T : (endsObject F [] ⟶ endsObject F u₀) →ₗ[k] (endsObject F u₀ ⟶ endsObject F []) →ₗ[k] k)
    (hT : ∀ a b (h : endsObject F u₀ ⟶ endsObject F u₀), T (a ≫ h) b = T a (h ≫ b))
    {μ : k} {y : Slice κ Coupon} (hy : y ∈ d.slices) {s t : List (TangleEnd κ)}
    {box : Coupon s t} (hgen : y.gen = .coupon box)
    (port : (CouponLabel.mk s t box).Port)
    (hport : ((CouponLabel.mk s t box).portEnd port).1 = δ)
    (heig : IsEigenAt f G (CouponLabel.mk s t box) μ port) :
    (∀ {u : List (TangleEnd κ)} {p p' : List (Slice κ Coupon)}, p₀ = p ++ p' →
      ∀ (hp : IsPath [] p u) (hp' : IsPath u p' u₀) (i : ℕ) (hi : i < u.length), u[i].1 = δ →
        T (evalPath F G p hp ≫ lineInsert f u i ≫ evalPath F G p' hp') (evalPath F G q₀ hq₀) =
          μ * T (evalPath F G p₀ hp₀) (evalPath F G q₀ hq₀)) ∧
    ∀ {u : List (TangleEnd κ)} {q q' : List (Slice κ Coupon)}, q₀ = q ++ q' →
      ∀ (hq : IsPath u₀ q u) (hq' : IsPath u q' []) (i : ℕ) (hi : i < u.length), u[i].1 = δ →
        T (evalPath F G p₀ hp₀) (evalPath F G q hq ≫ lineInsert f u i ≫ evalPath F G q' hq') =
          μ * T (evalPath F G p₀ hp₀) (evalPath F G q₀ hq₀) := by
  obtain ⟨b, h₁, h₂⟩ := exists_insert_const f G δ
    (μ * T (evalPath F G p₀ hp₀) (evalPath F G q₀ hq₀)) hd huniq hconn hp₀ hq₀ e
    (fun a c => T a c) hT
  suffices hb : b = true by
    exact ⟨fun hpp hp hp' i hi hδ => of_decide_eq_true ((h₁ hpp hp hp' i hi hδ).trans hb),
      fun hqq hq hq' i hi hδ => of_decide_eq_true ((h₂ hqq hq hq' i hi hδ).trans hb)⟩
  obtain ⟨l, gen, r⟩ := y
  obtain rfl : gen = .coupon box := hgen
  set y : Slice κ Coupon := ⟨l, .coupon box, r⟩ with hy_def
  have hsmul : ∀ (c : k) (h : endsObject F s ⟶ endsObject F t),
      padEnds F l r (c • h) = c • padEnds F l r h :=
    fun c h => (RenormalizedInvariant.padEndsLinear (k := k) l r).map_smul c h
  have hget : ∀ (m : List (TangleEnd κ)) (j : Fin m.length)
      (hi : l.length + j < (l ++ (m ++ r)).length),
      (l ++ (m ++ r))[l.length + (j : ℕ)] = m.get j := fun m j hi => by
    rw [List.getElem_append_right (by omega)]
    simp
  have hlt : ∀ (m : List (TangleEnd κ)) (j : Fin m.length),
      l.length + (j : ℕ) < (l ++ (m ++ r)).length := fun m j => by
    have := j.isLt
    simp
    omega
  -- the value at the line of the port, for either half
  rcases List.mem_append.1 (e ▸ hy : y ∈ p₀ ++ q₀) with hy | hy
  · obtain ⟨p, p', rfl⟩ := List.append_of_mem hy
    obtain ⟨_, hp, hrest⟩ := isPath_append_iff.1 hp₀
    obtain ⟨rfl, hp'⟩ := hrest
    have hall : evalPath F G _ hp₀ = evalPath F G p hp ≫ y.eval F G ≫ evalPath F G p' hp' := by
      rw [evalPath_append F G hp (show IsPath y.src (y :: p') u₀ from ⟨rfl, hp'⟩) hp₀]
      simp [evalPath]
    have hys : IsPath y.src (y :: p') u₀ := ⟨rfl, hp'⟩
    have hyt : IsPath [] (p ++ [y]) y.tgt := hp.append ⟨rfl, rfl⟩
    rcases port with j | j
    · refine (h₁ rfl hp hys (l.length + (j : ℕ)) (hlt s j) ?_).symm.trans (decide_eq_true ?_)
      · exact (congrArg Prod.fst (hget s j (hlt s j))).trans hport
      · rw [hall, ← smul_eq_mul (a := μ), ← LinearMap.smul_apply, ← map_smul]
        refine congrArg (fun a => T a (evalPath F G q₀ hq₀)) ?_
        have key : lineInsert f y.src (l.length + (j : ℕ)) ≫ y.eval F G = μ • y.eval F G :=
          (lineInsert_padEnds_bottom f l r (G box) j.isLt).trans
            ((congrArg (padEnds F l r) heig).trans (hsmul μ _))
        simp only [evalPath, eqToHom_refl, Category.id_comp, reassoc_of% key, Linear.comp_smul,
          Linear.smul_comp]
    · refine (h₁ (by simp : p ++ y :: p' = (p ++ [y]) ++ p') hyt hp' (l.length + (j : ℕ))
        (hlt t j) ?_).symm.trans (decide_eq_true ?_)
      · exact (congrArg Prod.fst (hget t j (hlt t j))).trans hport
      · rw [hall, ← smul_eq_mul (a := μ), ← LinearMap.smul_apply, ← map_smul]
        refine congrArg (fun a => T a (evalPath F G q₀ hq₀)) ?_
        rw [evalPath_append F G hp (show IsPath y.src [y] y.tgt from ⟨rfl, rfl⟩) hyt]
        have key : y.eval F G ≫ lineInsert f y.tgt (l.length + (j : ℕ)) = μ • y.eval F G :=
          (padEnds_lineInsert_top f l r (G box) j.isLt).trans
            ((congrArg (padEnds F l r) heig).trans (hsmul μ _))
        simp only [evalPath, eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc,
          reassoc_of% key, Linear.comp_smul, Linear.smul_comp]
  · obtain ⟨p, p', rfl⟩ := List.append_of_mem hy
    obtain ⟨_, hp, hrest⟩ := isPath_append_iff.1 hq₀
    obtain ⟨rfl, hp'⟩ := hrest
    have hall : evalPath F G _ hq₀ = evalPath F G p hp ≫ y.eval F G ≫ evalPath F G p' hp' := by
      rw [evalPath_append F G hp (show IsPath y.src (y :: p') [] from ⟨rfl, hp'⟩) hq₀]
      simp [evalPath]
    have hys : IsPath y.src (y :: p') [] := ⟨rfl, hp'⟩
    have hyt : IsPath u₀ (p ++ [y]) y.tgt := hp.append ⟨rfl, rfl⟩
    rcases port with j | j
    · refine (h₂ rfl hp hys (l.length + (j : ℕ)) (hlt s j) ?_).symm.trans (decide_eq_true ?_)
      · exact (congrArg Prod.fst (hget s j (hlt s j))).trans hport
      · rw [hall, ← smul_eq_mul (a := μ), ← map_smul]
        refine congrArg (T _) ?_
        have key : lineInsert f y.src (l.length + (j : ℕ)) ≫ y.eval F G = μ • y.eval F G :=
          (lineInsert_padEnds_bottom f l r (G box) j.isLt).trans
            ((congrArg (padEnds F l r) heig).trans (hsmul μ _))
        simp only [evalPath, eqToHom_refl, Category.id_comp, reassoc_of% key, Linear.comp_smul,
          Linear.smul_comp]
    · refine (h₂ (by simp : p ++ y :: p' = (p ++ [y]) ++ p') hyt hp' (l.length + (j : ℕ))
        (hlt t j) ?_).symm.trans (decide_eq_true ?_)
      · exact (congrArg Prod.fst (hget t j (hlt t j))).trans hport
      · rw [hall, ← smul_eq_mul (a := μ), ← map_smul]
        refine congrArg (T _) ?_
        rw [evalPath_append F G hp (show IsPath y.src [y] y.tgt from ⟨rfl, rfl⟩) hyt]
        have key : y.eval F G ≫ lineInsert f y.tgt (l.length + (j : ℕ)) = μ • y.eval F G :=
          (padEnds_lineInsert_top f l r (G box) j.isLt).trans
            ((congrArg (padEnds F l r) heig).trans (hsmul μ _))
        simp only [evalPath, eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc,
          reassoc_of% key, Linear.comp_smul, Linear.smul_comp]

end Linear

end Canon.SlicedTangle

end
