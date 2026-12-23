/-
Exchanging the two first vertices keeps the sums.
-/
import Canon.Bridge.Proofs.DouglasReutter.Locality.Relabelling
import Canon.Lemmas.DouglasReutter.Reorder.Swap.Pentagon
import Canon.Lemmas.DouglasReutter.Reorder.Swap.TriangleLaws

/-!
# Exchanging the two first vertices

The exchange of the two least vertices moves the simplices on their edge: this edge gets the
dual object, a triangle on it the bend of the adjoint of its 1-morphism, a tetrahedron on it
exchanges its associator spaces, and a 4-simplex on it changes its sign.  The exchanged 10j
symbol is the old one, so the sums stay.

* `DouglasReutter.Locality.isRelabelling_swap_zero_one`: the exchange is a relabelling.
-/

open Canon.Pachner

namespace DouglasReutter.Locality

open CategoryTheory Bicategory SemistrictMonoidal
open scoped Classical

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  {h : M.IsPrefusion k} {P : M.PlanarPivotal} {S : Pivotal P}

variable (h) in
/-- The twist of the exchange: a triangle gets the bend of the adjoint of its 1-morphism. -/
def swapTwist (hS : S.IsSpherical) : Twist h S where
  obj₁ A _ _ := S.dualObj A
  obj₂ _ _ Y := Y
  obj₃ _ X _ := X
  map t := Reorder.swapTri S t
  obj_mem hA hX hY := ⟨.inr ⟨_, hA, rfl⟩, .inl hY, .inl hX⟩
  obj_inj hA hY hX := ⟨by simpa only [S.dualObj_dualObj] using congrArg S.dualObj hA, hX, hY⟩
  simple_map {A X Y f} hf := have := hf; Reorder.simple_swapTri S h f
  exists_iso {A X Y} g hg := by
    obtain ⟨t, ⟨c⟩⟩ := Reorder.exists_swapIso S g
    have := hg
    exact ⟨t, Reorder.simple_of_swapIso S h c, ⟨c⟩⟩
  iso_iff {A X Y f g} _ _ := Reorder.nonempty_iso_swapTri_iff S f g
  dim_map {A X Y f} _ := Reorder.dim_swapTri S h hS f

variable {n : ℕ}

/-- The two least vertices lead the listing of a simplex on them. -/
theorem eq_zero_one {x y : Fin (n + 2)} (hxy : x < y) {s : Finset (Fin (n + 2))}
    (hs : ∀ v ∈ s, v = x ∨ v = y ∨ y < v) (h0 : 0 ∈ s) (h1 : 1 ∈ s) : x = 0 ∧ y = 1 := by
  have h01 : ((1 : Fin (n + 2)) : ℕ) = 1 := rfl
  have h00 : ((0 : Fin (n + 2)) : ℕ) = 0 := rfl
  simp only [Fin.lt_def, Fin.ext_iff] at *
  have := hs 0 h0
  have := hs 1 h1
  omega

variable (h) in
/-- The exchange of the two least vertices, moving the simplices on their edge. -/
def swapPattern (hS : S.IsSpherical) (n : ℕ) : (swapTwist h hS).Pattern (Fin (n + 2)) where
  perm := Equiv.swap 0 1
  moved s := 0 ∈ s ∧ 1 ∈ s
  moved_mono hst hs := ⟨hst hs.1, hst hs.2⟩
  strictMonoOn {s} hs a ha b hb hab := by
    have h01 : ((1 : Fin (n + 2)) : ℕ) = 1 := rfl
    have h00 : ((0 : Fin (n + 2)) : ℕ) = 0 := rfl
    have hne : ¬(a = 0 ∧ b = 1) := by
      rintro ⟨rfl, rfl⟩
      exact hs ⟨ha, hb⟩
    simp only [Equiv.swap_apply_def]
    split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega
  roles {x y z} hxy hyz hm o := by
    obtain ⟨rfl, rfl⟩ := eq_zero_one hxy (fun v hv => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> simp [hyz]) hm.1 hm.2
    have hz₀ : z ≠ 0 := (hxy.trans hyz).ne'
    have hz₁ : z ≠ 1 := hyz.ne'
    refine ⟨0, 1, z, hxy, hyz, by simp [Equiv.swap_apply_of_ne_of_ne hz₀ hz₁, Finset.insert_comm],
      fun o' ho' => ?_⟩
    have e₁ := ho' {0, 1} (by simp [Finset.insert_subset_iff]) (Finset.card_pair hxy.ne)
    have e₂ := ho' {0, z} (by simp [Finset.insert_subset_iff]) (Finset.card_pair hz₀.symm)
    have e₃ := ho' {1, z} (by simp) (Finset.card_pair hz₁.symm)
    simp only [Finset.image_insert, Finset.image_singleton, Equiv.swap_apply_left,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hz₀ hz₁, Finset.mem_insert,
      Finset.mem_singleton, hxy.ne, hxy.ne', hz₀.symm, hz₁.symm, or_false, or_true, and_true,
      and_false, if_true, if_false] at e₁ e₂ e₃
    exact ⟨((congrArg o' (Finset.pair_comm 0 1)).trans e₁).symm, e₂.symm, e₃.symm⟩

variable (hS : S.IsSpherical) {ω : Palette M} (R : Choice ω (Fin (n + 2)))

/-- The exchange of a tetrahedron. -/
noncomputable def swapTetTwist : (swapPattern h hS n).TetTwist R where
  tet τ := ⟨S.dualObj τ.o₀₁, τ.o₀₂, τ.o₂₃, τ.o₁₂, τ.o₀₃, τ.o₁₃,
    (swapTwist h hS).mapHom ω τ.t₀₁₂,
    ⟨τ.t₁₂₃.1, ((swapTwist h hS).le_palette ω).hom _ _ _ τ.t₁₂₃.2⟩,
    ⟨τ.t₀₂₃.1, ((swapTwist h hS).le_palette ω).hom _ _ _ τ.t₀₂₃.2⟩,
    (swapTwist h hS).mapHom ω τ.t₀₁₃⟩
  pos τ := Reorder.swapPos S τ.t₀₂₃.1 τ.t₁₂₃.1 h (Iso.refl _) (Iso.refl _)
  neg τ := Reorder.swapNeg S τ.t₀₂₃.1 τ.t₁₂₃.1 h (Iso.refl _) (Iso.refl _)
  pairing τ α β := congrArg h.endUnitEquiv <| (S.backTrace_comp_comm _ _).trans
    ((Reorder.backTrace_swapNeg_swapPos S τ.t₀₂₃.1 τ.t₁₂₃.1 h _ _ hS α β).trans
      (S.backTrace_comp_comm _ _))
  faces {f s τ} hm hf _ := by
    obtain ⟨a, b, c, d, hab, hbc, hcd, rfl, f₀, f₁, f₂, f₃⟩ := hf
    obtain ⟨rfl, rfl⟩ := eq_zero_one hab (fun v hv => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> simp [hbc, hbc.trans hcd]) hm.1 hm.2
    have hc₀ : c ≠ 0 := (hab.trans hbc).ne'
    have hc₁ : c ≠ 1 := hbc.ne'
    have hd₀ : d ≠ 0 := ((hab.trans hbc).trans hcd).ne'
    have hd₁ : d ≠ 1 := (hbc.trans hcd).ne'
    refine ⟨0, 1, c, d, hab, hbc, hcd, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [swapPattern, Equiv.symm_swap, Finset.image_insert, Finset.image_singleton,
        Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hc₀ hc₁,
        Equiv.swap_apply_of_ne_of_ne hd₀ hd₁]
    · exact Finset.insert_comm _ _ _
    · rw [f₁, Twist.Pattern.low, if_neg (by simp [hab.ne', hc₁.symm, hd₁.symm])]
      rfl
    · rw [f₀, Twist.Pattern.low, if_neg (by simp [hab.ne, hc₀.symm, hd₀.symm])]
      rfl
    · rw [Finset.insert_comm 1 0, f₂, Twist.Pattern.low, if_pos (by simp)]
      rfl
    · rw [Finset.insert_comm 1 0, f₃, Twist.Pattern.low, if_pos (by simp)]
      rfl

/-- **The exchanged weight of a 4-simplex** on the edge is the old one. -/
theorem pentWeightWith_swap (ε : ℤˣ) (Q : PentLabel ω)
    (c₀ : Fin (Module.finrank k (Q.face₀.left ⟶ Q.face₀.right)))
    (c₁ : Fin (Module.finrank k (Q.face₁.left ⟶ Q.face₁.right)))
    (c₂ : Fin (Module.finrank k (Q.face₂.left ⟶ Q.face₂.right)))
    (c₃ : Fin (Module.finrank k (Q.face₃.left ⟶ Q.face₃.right)))
    (c₄ : Fin (Module.finrank k (Q.face₄.left ⟶ Q.face₄.right)))
    (Φ₂ Φ₃ Φ₄ : Frame h S ((swapTwist h hS).palette ω))
    (x₂ : Φ₂.basis ((swapTetTwist hS R).tet Q.face₂)
        (Fin.cast ((swapTetTwist hS R).finrank_tet _) c₂) =
      (swapTetTwist hS R).pos _ (Q.face₂.dualFamily h S c₂))
    (y₂ : Φ₂.dual ((swapTetTwist hS R).tet Q.face₂)
        (Fin.cast ((swapTetTwist hS R).finrank_tet _) c₂) =
      (swapTetTwist hS R).neg _ (Q.face₂.posBasis h c₂))
    (x₃ : Φ₃.basis ((swapTetTwist hS R).tet Q.face₃)
        (Fin.cast ((swapTetTwist hS R).finrank_tet _) c₃) =
      (swapTetTwist hS R).pos _ (Q.face₃.dualFamily h S c₃))
    (y₃ : Φ₃.dual ((swapTetTwist hS R).tet Q.face₃)
        (Fin.cast ((swapTetTwist hS R).finrank_tet _) c₃) =
      (swapTetTwist hS R).neg _ (Q.face₃.posBasis h c₃))
    (x₄ : Φ₄.basis ((swapTetTwist hS R).tet Q.face₄)
        (Fin.cast ((swapTetTwist hS R).finrank_tet _) c₄) =
      (swapTetTwist hS R).pos _ (Q.face₄.dualFamily h S c₄))
    (y₄ : Φ₄.dual ((swapTetTwist hS R).tet Q.face₄)
        (Fin.cast ((swapTetTwist hS R).finrank_tet _) c₄) =
      (swapTetTwist hS R).neg _ (Q.face₄.posBasis h c₄)) :
    pentWeightWith h S (decide (-ε = 1)) ![stdFrame _ h S, stdFrame _ h S, Φ₂, Φ₃, Φ₄]
        ![.ofTet (Q.face₁.map ((swapTwist h hS).le_palette ω)) c₁,
          .ofTet (Q.face₀.map ((swapTwist h hS).le_palette ω)) c₀,
          .ofTet ((swapTetTwist hS R).tet Q.face₂)
            (Fin.cast ((swapTetTwist hS R).finrank_tet _) c₂),
          .ofTet ((swapTetTwist hS R).tet Q.face₃)
            (Fin.cast ((swapTetTwist hS R).finrank_tet _) c₃),
          .ofTet ((swapTetTwist hS R).tet Q.face₄)
            (Fin.cast ((swapTetTwist hS R).finrank_tet _) c₄)] =
      pentValue h S (decide (ε = 1)) Q c₀ c₁ c₂ c₃ c₄ := by
  let T := swapTwist h hS
  let up {A X Y : B} (g : ω.hom A X Y) : (T.palette ω).hom A X Y :=
    ⟨g.1, (T.le_palette ω).hom _ _ _ g.2⟩
  let Q' : PentLabel (T.palette ω) :=
    ⟨S.dualObj Q.o₀₁, Q.o₁₂, Q.o₁₃, Q.o₁₄, Q.o₀₂, Q.o₀₃, Q.o₀₄, Q.o₂₃, Q.o₂₄, Q.o₃₄,
      T.mapHom ω Q.t₀₁₂, T.mapHom ω Q.t₀₁₃, T.mapHom ω Q.t₀₁₄, up Q.t₁₂₃, up Q.t₁₂₄, up Q.t₁₃₄,
      up Q.t₀₂₃, up Q.t₀₂₄, up Q.t₀₃₄, up Q.t₂₃₄⟩
  refine (pentWeightWith_eq_of_eq h S _ (Q := Q') (c₀ := c₁) (c₁ := c₀)
    (c₂ := Fin.cast ((swapTetTwist hS R).finrank_tet Q.face₂) c₂)
    (c₃ := Fin.cast ((swapTetTwist hS R).finrank_tet Q.face₃) c₃)
    (c₄ := Fin.cast ((swapTetTwist hS R).finrank_tet Q.face₄) c₄) rfl).trans ?_
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [decide_eq_true (rfl : (1 : ℤˣ) = 1), decide_eq_false (show ¬(-1 : ℤˣ) = 1 by decide)]
    simp only [symbolAt, Matrix.cons_val]
    refine Eq.trans ?_ (Reorder.negValue_swap h S Q.t₁₂₃.1 Q.t₂₃₄.1 Q.t₀₂₃.1 Q.t₁₂₄.1 Q.t₁₃₄.1
      Q.t₀₂₄.1 Q.t₀₃₄.1 (Iso.refl _) (Iso.refl _) (Iso.refl _) hS
      (Q.face₄.posBasis h c₄) (Q.face₂.posBasis h c₂) (Q.face₀.posBasis h c₀)
      (Q.face₃.dualFamily h S c₃) (Q.face₁.dualFamily h S c₁))
    exact congr (congr (congr (congr (congrArg _ ((stdFrame _ h S).vec_ofTet Q'.face₁ c₀).1)
      ((Φ₃.vec_ofTet Q'.face₃ _).1.trans x₃)) ((stdFrame _ h S).vec_ofTet Q'.face₀ c₁).2)
      ((Φ₂.vec_ofTet Q'.face₂ _).2.trans y₂)) ((Φ₄.vec_ofTet Q'.face₄ _).2.trans y₄)
  · rw [decide_eq_true (neg_neg (1 : ℤˣ)), decide_eq_false (show ¬(-1 : ℤˣ) = 1 by decide)]
    simp only [symbolAt, Matrix.cons_val]
    refine Eq.trans ?_ (Reorder.posValue_swap h S Q.t₁₂₃.1 Q.t₂₃₄.1 Q.t₀₂₃.1 Q.t₁₂₄.1 Q.t₁₃₄.1
      Q.t₀₂₄.1 Q.t₀₃₄.1 (Iso.refl _) (Iso.refl _) (Iso.refl _) hS
      (Q.face₁.posBasis h c₁) (Q.face₃.posBasis h c₃) (Q.face₀.dualFamily h S c₀)
      (Q.face₂.dualFamily h S c₂) (Q.face₄.dualFamily h S c₄))
    exact congr (congr (congr (congr (congrArg _ ((Φ₄.vec_ofTet Q'.face₄ _).1.trans x₄))
      ((Φ₂.vec_ofTet Q'.face₂ _).1.trans x₂)) ((stdFrame _ h S).vec_ofTet Q'.face₀ c₁).1)
      ((Φ₃.vec_ofTet Q'.face₃ _).2.trans y₃)) ((stdFrame _ h S).vec_ofTet Q'.face₁ c₀).2

variable (h) in
include hS in
/-- **Exchanging the two least vertices is a relabelling.** -/
theorem isRelabelling_swap_zero_one (n : ℕ) :
    IsRelabelling h S (Equiv.swap (0 : Fin (n + 2)) 1) := by
  intro ρ R hR
  refine ⟨_, (swapPattern h hS n).choice R, (swapPattern h hS n).isComplete_choice hR,
    fun F Sp σ hF f₀ f₁ => (swapTetTwist hS R).complexSum_eq hR hS ?_ Sp hF f₀ f₁⟩
  intro Φ hΦ σ f a b c d e hab hbc hcd hde hm Q c₀ c₁ c₂ c₃ c₄ l₀ l₁ l₂ l₃ l₄ _ _ r₂ r₃ r₄
  obtain ⟨rfl, rfl⟩ := eq_zero_one hab (fun v hv => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;>
      simp [hbc, hbc.trans hcd, (hbc.trans hcd).trans hde]) hm.1 hm.2
  have hne : ∀ v, c ≤ v → v ≠ (0 : Fin (n + 2)) ∧ v ≠ 1 := fun v hv =>
    ⟨(hab.trans (hbc.trans_le hv)).ne', (hbc.trans_le hv).ne'⟩
  have hfix : ∀ v, c ≤ v → Equiv.swap (0 : Fin (n + 2)) 1 v = v := fun v hv =>
    Equiv.swap_apply_of_ne_of_ne (hne v hv).1 (hne v hv).2
  obtain ⟨hc₀, hc₁⟩ := hne c le_rfl
  obtain ⟨hd₀, hd₁⟩ := hne d hcd.le
  obtain ⟨he₀, he₁⟩ := hne e (hcd.trans hde).le
  set s : Finset (Fin (n + 2)) := {0, 1, c, d, e}
  have hsign : permSign (Equiv.swap (0 : Fin (n + 2)) 1) s = -1 := by
    obtain ⟨h5, -⟩ := erase_orderEmbOfFin_five hab hbc hcd hde
    have hm : StrictMono ![0, 1, c, d, e] := Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i <;> simp [hab, hbc, hcd, hde]
    rw [permSign_eq _ h5, ← Finset.orderEmbOfFin_unique h5 (f := ![0, 1, c, d, e])
      (fun i => by fin_cases i <;> simp) hm,
      show ⇑(Equiv.swap (0 : Fin (n + 2)) 1) ∘ ![0, 1, c, d, e] =
          ![0, 1, c, d, e] ∘ ⇑(Equiv.swap (0 : Fin 5) 1) from funext fun i => by
        fin_cases i <;>
          simp [Equiv.swap_apply_def, hc₀, hc₁, hd₀, hd₁, he₀, he₁],
      tupleSign_comp hm.injective, tupleSign_of_strictMono hm, mul_one,
      Equiv.Perm.sign_swap (by decide)]
  -- the faces after the exchange
  let Θ := swapTetTwist (h := h) hS R
  let T := swapTwist h hS
  have himg : s.image (Equiv.swap 0 1) = s := by
    simp [s, hfix c le_rfl, hfix d hcd.le, hfix e (hcd.trans hde).le, Finset.insert_comm]
  have hpush : ∀ t, Θ.push f (t.image (Equiv.swap 0 1)) = Θ.label t (f t) := fun t =>
    congrArg (fun u => Θ.label u (f u)) ((swapPattern h hS n).image_symm_image t)
  have hmoved : ∀ t : Finset (Fin (n + 2)), 0 ∈ t → 1 ∈ t → (swapPattern h hS n).moved t :=
    fun t h0 h1 => ⟨h0, h1⟩
  have p₀ : Θ.push f {1, c, d, e} = .ofTet (Q.face₁.map (T.le_palette ρ)) c₁ ∧
      Φ {1, c, d, e} = stdFrame _ h S := by
    have e₀ : ({0, c, d, e} : Finset (Fin (n + 2))).image (Equiv.swap 0 1) = {1, c, d, e} := by
      simp [hfix c le_rfl, hfix d hcd.le, hfix e (hcd.trans hde).le]
    have hn : ¬(swapPattern h hS n).moved {0, c, d, e} := by
      simp [swapPattern, hc₁.symm, hd₁.symm, he₁.symm, hab.ne']
    refine ⟨?_, e₀ ▸ hΦ.std hn⟩
    rw [← e₀, hpush, l₁, Θ.label_of_not_moved hn]
  have p₁ : Θ.push f {0, c, d, e} = .ofTet (Q.face₀.map (T.le_palette ρ)) c₀ ∧
      Φ {0, c, d, e} = stdFrame _ h S := by
    have e₁ : ({1, c, d, e} : Finset (Fin (n + 2))).image (Equiv.swap 0 1) = {0, c, d, e} := by
      simp [hfix c le_rfl, hfix d hcd.le, hfix e (hcd.trans hde).le]
    have hn : ¬(swapPattern h hS n).moved {1, c, d, e} := by
      simp [swapPattern, hc₀.symm, hd₀.symm, he₀.symm, hab.ne]
    refine ⟨?_, e₁ ▸ hΦ.std hn⟩
    rw [← e₁, hpush, l₀, Θ.label_of_not_moved hn]
  have pm : ∀ (p q : Fin (n + 2)) (τ : TetLabel ρ) i, c ≤ p → c ≤ q →
      f {0, 1, p, q} = .ofTet τ i → FitsTet R {0, 1, p, q} τ →
      Θ.push f {0, 1, p, q} = .ofTet (Θ.tet τ) (Fin.cast (Θ.finrank_tet τ) i) ∧
        (Φ {0, 1, p, q}).basis (Θ.tet τ) (Fin.cast (Θ.finrank_tet τ) i) =
          Θ.pos τ (τ.dualFamily h S i) ∧
        (Φ {0, 1, p, q}).dual (Θ.tet τ) (Fin.cast (Θ.finrank_tet τ) i) =
          Θ.neg τ (τ.posBasis h i) := by
    intro p q τ i hp hq hl hfit
    have hm := hmoved {0, 1, p, q} (by simp) (by simp)
    have e : ({0, 1, p, q} : Finset (Fin (n + 2))).image (Equiv.swap 0 1) = {0, 1, p, q} := by
      simp [hfix p hp, hfix q hq, Finset.insert_comm]
    refine ⟨?_, e ▸ hΦ.basis hm hfit i, e ▸ hΦ.dual hm hfit i⟩
    rw [← congrArg (Θ.push f) e, hpush, hl, Θ.label_of_moved hm]
  obtain ⟨q₂, x₂, y₂⟩ := pm d e _ c₂ hcd.le (hcd.trans hde).le l₂ r₂
  obtain ⟨q₃, x₃, y₃⟩ := pm c e _ c₃ le_rfl (hcd.trans hde).le l₃ r₃
  obtain ⟨q₄, x₄, y₄⟩ := pm c d _ c₄ le_rfl hcd.le l₄ r₄
  have hσ := relabelSign_image (Equiv.swap (0 : Fin (n + 2)) 1) σ s
  rw [hsign, neg_one_mul, himg] at hσ
  change weightWith h S _ Φ (relabelSign (Equiv.swap 0 1) σ) (Θ.push f)
    (s.image (Equiv.swap 0 1)) = _
  rw [himg, weightWith_five h S _ _ Φ hab hbc hcd hde, hσ, p₀.1, p₀.2, p₁.1, p₁.2, q₂, q₃, q₄]
  exact pentWeightWith_swap hS R (σ s) Q c₀ c₁ c₂ c₃ c₄ _ _ _ x₂ y₂ x₃ y₃ x₄ y₄

end DouglasReutter.Locality
