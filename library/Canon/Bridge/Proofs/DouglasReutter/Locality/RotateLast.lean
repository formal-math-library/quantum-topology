/-
Moving the last vertex to the front keeps the sums.
-/
import Canon.Bridge.Proofs.DouglasReutter.Locality.Relabelling
import Canon.Lemmas.DouglasReutter.Reorder.Rotation.Pentagon
import Canon.Lemmas.DouglasReutter.Reorder.Rotation.Triangle
import Mathlib.GroupTheory.Perm.Fin

/-!
# Moving the last vertex to the front

The cyclic move of the greatest vertex to the front moves the simplices on that vertex: their
edges at it get the dual objects, a triangle at it the partner of its 1-morphism under the
rotation, a tetrahedron at it exchanges its associator spaces, and a 4-simplex at it keeps its
sign, as a cycle of five is even.  The rotated 10j symbol is the old one, so the sums stay.

* `DouglasReutter.Locality.isRelabelling_finRotate`: the move is a relabelling.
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

variable (S) in
/-- The partner of a triangle under the rotation. -/
noncomputable def rotTri {A X Y : B} (f : M.tensorObj A X ⟶ Y) :
    M.tensorObj (S.dualObj Y) A ⟶ S.dualObj X :=
  (Reorder.exists_rotIso S f).choose

variable (S) in
/-- The isomorphism of bends of a triangle and its partner. -/
noncomputable def rotTriIso {A X Y : B} (f : M.tensorObj A X ⟶ Y) :
    Reorder.RotIso S f (rotTri S f) :=
  (Reorder.exists_rotIso S f).choose_spec.some

variable (h) in
/-- The twist of the rotation: a triangle gets its partner. -/
noncomputable def rotTwist (hS : S.IsSpherical) : Twist h S where
  obj₁ _ _ Y := S.dualObj Y
  obj₂ A _ _ := A
  obj₃ _ X _ := S.dualObj X
  map f := rotTri S f
  obj_mem hA hX hY := ⟨.inr ⟨_, hY, rfl⟩, .inl hA, .inr ⟨_, hX, rfl⟩⟩
  obj_inj hY hA hX := ⟨hA, by simpa only [S.dualObj_dualObj] using congrArg S.dualObj hX,
    by simpa only [S.dualObj_dualObj] using congrArg S.dualObj hY⟩
  simple_map {A X Y f} hf := (Reorder.simple_iff_of_rotIso S (rotTriIso S f)).1 hf
  exists_iso {A X Y} g hg := by
    obtain ⟨f, ⟨c⟩⟩ := Reorder.exists_rotIso_left S g
    exact ⟨f, (Reorder.simple_iff_of_rotIso S c).2 hg,
      (Reorder.nonempty_iso_iff_of_rotIso S c (rotTriIso S f)).1 ⟨Iso.refl _⟩⟩
  iso_iff {A X Y f g} _ _ :=
    (Reorder.nonempty_iso_iff_of_rotIso S (rotTriIso S f) (rotTriIso S g)).symm
  dim_map {A X Y f} _ := Reorder.dim_eq_of_rotIso S h hS (rotTriIso S f)

variable {n : ℕ}

/-- Away from the last vertex the rotation adds one. -/
theorem val_finRotate {v : Fin (n + 2)} (hv : v ≠ Fin.last (n + 1)) :
    (finRotate (n + 2) v).val = v.val + 1 :=
  coe_finRotate_of_ne_last hv

/-- The greatest vertex ends the listing of a simplex at it. -/
theorem eq_last {z : Fin (n + 2)} {s : Finset (Fin (n + 2))} (hs : ∀ v ∈ s, v ≤ z)
    (hl : Fin.last (n + 1) ∈ s) : z = Fin.last (n + 1) :=
  le_antisymm (Fin.le_last z) (hs _ hl)

/-- The rotation keeps the order below the last vertex, and what it moves is positive there. -/
theorem finRotate_lt_finRotate {v w : Fin (n + 2)} (hvw : v < w) (hw : w ≠ Fin.last (n + 1)) :
    0 < finRotate (n + 2) v ∧ finRotate (n + 2) v < finRotate (n + 2) w := by
  have hv : v ≠ Fin.last (n + 1) := ne_of_lt (hvw.trans_le (Fin.le_last w))
  have := Fin.lt_def.1 hvw
  rw [Fin.lt_def, Fin.lt_def, val_finRotate hv, val_finRotate hw, Fin.val_zero]
  omega

/-- A cycle of five vertices keeps the sign. -/
theorem permSign_finRotate {a b c d : Fin (n + 2)} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hde : d < Fin.last (n + 1)) :
    permSign (finRotate (n + 2)) {a, b, c, d, Fin.last (n + 1)} = 1 := by
  obtain ⟨ha₀, hab'⟩ := finRotate_lt_finRotate hab (hbc.trans (hcd.trans hde)).ne
  have hbc' := (finRotate_lt_finRotate hbc (hcd.trans hde).ne).2
  have hcd' := (finRotate_lt_finRotate hcd hde.ne).2
  set π := finRotate (n + 2)
  obtain ⟨h5, -⟩ := erase_orderEmbOfFin_five hab hbc hcd hde
  have hm : StrictMono ![a, b, c, d, Fin.last (n + 1)] :=
    Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp [hab, hbc, hcd, hde]
  have hm' : StrictMono ![0, π a, π b, π c, π d] := Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i <;> simp [ha₀, hab', hbc', hcd']
  rw [permSign_eq _ h5, ← Finset.orderEmbOfFin_unique h5 (f := ![a, b, c, d, Fin.last (n + 1)])
    (fun i => by fin_cases i <;> simp []) hm,
    show ⇑π ∘ ![a, b, c, d, Fin.last (n + 1)] = ![0, π a, π b, π c, π d] ∘ ⇑(finRotate 5) from
      funext fun i => by fin_cases i <;> simp [π],
    tupleSign_comp hm'.injective, tupleSign_of_strictMono hm', mul_one, sign_finRotate]
  rfl

variable (h) in
/-- The rotation, moving the simplices at the last vertex. -/
noncomputable def rotPattern (hS : S.IsSpherical) (n : ℕ) :
    (rotTwist h hS).Pattern (Fin (n + 2)) where
  perm := finRotate (n + 2)
  moved s := Fin.last (n + 1) ∈ s
  moved_mono hst hs := hst hs
  strictMonoOn {s} hs a _ b hb hab := (finRotate_lt_finRotate hab fun e => hs (e ▸ hb)).2
  roles {x y z} hxy hyz hm o := by
    obtain rfl := eq_last (z := z) (fun v hv => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> simp [hyz.le, (hxy.trans hyz).le]) hm
    obtain ⟨hx₀, hxy'⟩ := finRotate_lt_finRotate hxy hyz.ne
    refine ⟨0, finRotate (n + 2) x, finRotate (n + 2) y, hx₀, hxy', ?_, fun o' ho' => ?_⟩
    · ext v
      simp
      tauto
    have e₁ := ho' {x, Fin.last (n + 1)} (by simp [Finset.insert_subset_iff])
      (Finset.card_pair (hxy.trans hyz).ne)
    have e₂ := ho' {x, y} (by simp [Finset.insert_subset_iff]) (Finset.card_pair hxy.ne)
    have e₃ := ho' {y, Fin.last (n + 1)} (by simp) (Finset.card_pair hyz.ne)
    simp only [Finset.image_insert, Finset.image_singleton, finRotate_last, Finset.mem_insert,
      Finset.mem_singleton, (hxy.trans hyz).ne', hyz.ne', or_false, or_true, if_true, if_false]
      at e₁ e₂ e₃
    exact ⟨((congrArg o' (Finset.pair_comm _ _)).trans e₁).symm, e₂.symm,
      ((congrArg o' (Finset.pair_comm _ _)).trans e₃).symm⟩

variable (hS : S.IsSpherical) {ω : Palette M} (R : Choice ω (Fin (n + 2)))

/-- The rotation of a tetrahedron. -/
noncomputable def rotTetTwist : (rotPattern h hS n).TetTwist R where
  tet τ := ⟨S.dualObj τ.o₀₃, τ.o₀₁, τ.o₁₂, S.dualObj τ.o₁₃, τ.o₀₂, S.dualObj τ.o₂₃,
    (rotTwist h hS).mapHom ω τ.t₀₁₃, (rotTwist h hS).mapHom ω τ.t₁₂₃,
    ⟨τ.t₀₁₂.1, ((rotTwist h hS).le_palette ω).hom _ _ _ τ.t₀₁₂.2⟩,
    (rotTwist h hS).mapHom ω τ.t₀₂₃⟩
  pos τ := Reorder.rotNeg S h τ.t₀₁₂.1 (rotTriIso S τ.t₀₁₃.1) (rotTriIso S τ.t₀₂₃.1)
    (rotTriIso S τ.t₁₂₃.1)
  neg τ := Reorder.rotPos S h τ.t₀₁₂.1 (rotTriIso S τ.t₀₁₃.1) (rotTriIso S τ.t₀₂₃.1)
    (rotTriIso S τ.t₁₂₃.1)
  pairing τ α β := congrArg h.endUnitEquiv <|
    (Reorder.backTrace_rotNeg_rotPos S h _ _ _ hS α β).trans (S.backTrace_comp_comm _ _)
  faces {f s τ} hm hf _ := by
    obtain ⟨a, b, c, d, hab, hbc, hcd, rfl, f₀, f₁, f₂, f₃⟩ := hf
    obtain rfl := eq_last (z := d) (fun v hv => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;>
        simp [hcd.le, (hbc.trans hcd).le, (hab.trans (hbc.trans hcd)).le]) hm
    obtain ⟨ha₀, hab'⟩ := finRotate_lt_finRotate hab (hbc.trans hcd).ne
    have hbc' := (finRotate_lt_finRotate hbc hcd.ne).2
    have hpre : ∀ p q : Fin (n + 2),
        ({0, finRotate (n + 2) p, finRotate (n + 2) q} : Finset (Fin (n + 2))).image
          (rotPattern h hS n).perm.symm = {p, q, Fin.last (n + 1)} := fun p q => by
      have h0 : (finRotate (n + 2)).symm 0 = Fin.last (n + 1) :=
        (Equiv.symm_apply_eq _).2 finRotate_last.symm
      ext v
      simp [rotPattern, h0]
      tauto
    refine ⟨0, _, _, _, ha₀, hab', hbc', ?_, ?_, ?_, ?_, ?_⟩
    · ext v
      simp [rotPattern]
      tauto
    · have e : ({finRotate (n + 2) a, finRotate (n + 2) b, finRotate (n + 2) c} :
          Finset (Fin (n + 2))).image (rotPattern h hS n).perm.symm = {a, b, c} := by
        simp [rotPattern]
      show (rotPattern h hS n).low _ _ = _
      rw [e, f₃, Twist.Pattern.low, if_neg (by
        simp [rotPattern, hcd.ne', (hbc.trans hcd).ne', (hab.trans (hbc.trans hcd)).ne'])]
      rfl
    · show (rotPattern h hS n).low _ _ = _
      rw [hpre, f₀, Twist.Pattern.low, if_pos (by simp [rotPattern])]
      rfl
    · show (rotPattern h hS n).low _ _ = _
      rw [hpre, f₁, Twist.Pattern.low, if_pos (by simp [rotPattern])]
      rfl
    · show (rotPattern h hS n).low _ _ = _
      rw [hpre, f₂, Twist.Pattern.low, if_pos (by simp [rotPattern])]
      rfl

/-- **The rotated weight of a 4-simplex** at the last vertex is the old one. -/
theorem pentWeightWith_rot (ε : ℤˣ) (Q : PentLabel ω)
    (c₀ : Fin (Module.finrank k (Q.face₀.left ⟶ Q.face₀.right)))
    (c₁ : Fin (Module.finrank k (Q.face₁.left ⟶ Q.face₁.right)))
    (c₂ : Fin (Module.finrank k (Q.face₂.left ⟶ Q.face₂.right)))
    (c₃ : Fin (Module.finrank k (Q.face₃.left ⟶ Q.face₃.right)))
    (c₄ : Fin (Module.finrank k (Q.face₄.left ⟶ Q.face₄.right)))
    (Φ₀ Φ₁ Φ₂ Φ₃ : Frame h S ((rotTwist h hS).palette ω))
    (x₀ : Φ₀.basis ((rotTetTwist hS R).tet Q.face₀)
        (Fin.cast ((rotTetTwist hS R).finrank_tet Q.face₀) c₀) =
      (rotTetTwist hS R).pos _ (Q.face₀.dualFamily h S c₀))
    (y₀ : Φ₀.dual ((rotTetTwist hS R).tet Q.face₀)
        (Fin.cast ((rotTetTwist hS R).finrank_tet Q.face₀) c₀) =
      (rotTetTwist hS R).neg _ (Q.face₀.posBasis h c₀))
    (x₁ : Φ₁.basis ((rotTetTwist hS R).tet Q.face₁)
        (Fin.cast ((rotTetTwist hS R).finrank_tet Q.face₁) c₁) =
      (rotTetTwist hS R).pos _ (Q.face₁.dualFamily h S c₁))
    (y₁ : Φ₁.dual ((rotTetTwist hS R).tet Q.face₁)
        (Fin.cast ((rotTetTwist hS R).finrank_tet Q.face₁) c₁) =
      (rotTetTwist hS R).neg _ (Q.face₁.posBasis h c₁))
    (x₂ : Φ₂.basis ((rotTetTwist hS R).tet Q.face₂)
        (Fin.cast ((rotTetTwist hS R).finrank_tet Q.face₂) c₂) =
      (rotTetTwist hS R).pos _ (Q.face₂.dualFamily h S c₂))
    (y₂ : Φ₂.dual ((rotTetTwist hS R).tet Q.face₂)
        (Fin.cast ((rotTetTwist hS R).finrank_tet Q.face₂) c₂) =
      (rotTetTwist hS R).neg _ (Q.face₂.posBasis h c₂))
    (x₃ : Φ₃.basis ((rotTetTwist hS R).tet Q.face₃)
        (Fin.cast ((rotTetTwist hS R).finrank_tet Q.face₃) c₃) =
      (rotTetTwist hS R).pos _ (Q.face₃.dualFamily h S c₃))
    (y₃ : Φ₃.dual ((rotTetTwist hS R).tet Q.face₃)
        (Fin.cast ((rotTetTwist hS R).finrank_tet Q.face₃) c₃) =
      (rotTetTwist hS R).neg _ (Q.face₃.posBasis h c₃)) :
    pentWeightWith h S (decide (ε = 1)) ![stdFrame _ h S, Φ₀, Φ₁, Φ₂, Φ₃]
        ![.ofTet (Q.face₄.map ((rotTwist h hS).le_palette ω)) c₄,
          .ofTet ((rotTetTwist hS R).tet Q.face₀)
            (Fin.cast ((rotTetTwist hS R).finrank_tet Q.face₀) c₀),
          .ofTet ((rotTetTwist hS R).tet Q.face₁)
            (Fin.cast ((rotTetTwist hS R).finrank_tet Q.face₁) c₁),
          .ofTet ((rotTetTwist hS R).tet Q.face₂)
            (Fin.cast ((rotTetTwist hS R).finrank_tet Q.face₂) c₂),
          .ofTet ((rotTetTwist hS R).tet Q.face₃)
            (Fin.cast ((rotTetTwist hS R).finrank_tet Q.face₃) c₃)] =
      pentValue h S (decide (ε = 1)) Q c₀ c₁ c₂ c₃ c₄ := by
  let T := rotTwist h hS
  let up {A X Y : B} (g : ω.hom A X Y) : (T.palette ω).hom A X Y :=
    ⟨g.1, (T.le_palette ω).hom _ _ _ g.2⟩
  let Q' : PentLabel (T.palette ω) :=
    ⟨S.dualObj Q.o₀₄, S.dualObj Q.o₁₄, S.dualObj Q.o₂₄, S.dualObj Q.o₃₄, Q.o₀₁, Q.o₀₂, Q.o₀₃,
      Q.o₁₂, Q.o₁₃, Q.o₂₃, T.mapHom ω Q.t₀₁₄, T.mapHom ω Q.t₀₂₄, T.mapHom ω Q.t₀₃₄,
      T.mapHom ω Q.t₁₂₄, T.mapHom ω Q.t₁₃₄, T.mapHom ω Q.t₂₃₄, up Q.t₀₁₂, up Q.t₀₁₃, up Q.t₀₂₃,
      up Q.t₁₂₃⟩
  refine (pentWeightWith_eq_of_eq h S _ (Q := Q') (c₀ := c₄)
    (c₁ := Fin.cast ((rotTetTwist hS R).finrank_tet Q.face₀) c₀)
    (c₂ := Fin.cast ((rotTetTwist hS R).finrank_tet Q.face₁) c₁)
    (c₃ := Fin.cast ((rotTetTwist hS R).finrank_tet Q.face₂) c₂)
    (c₄ := Fin.cast ((rotTetTwist hS R).finrank_tet Q.face₃) c₃) rfl).trans ?_
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [decide_eq_true (rfl : (1 : ℤˣ) = 1)]
    simp only [symbolAt, Matrix.cons_val]
    refine Eq.trans ?_ (Reorder.posValue_rot S Q.t₀₁₂.1 Q.t₁₂₃.1 Q.t₀₁₃.1 Q.t₀₂₃.1
      (rotTriIso S Q.t₀₁₄.1) (rotTriIso S Q.t₀₂₄.1) (rotTriIso S Q.t₀₃₄.1)
      (rotTriIso S Q.t₁₂₄.1) (rotTriIso S Q.t₁₃₄.1) (rotTriIso S Q.t₂₃₄.1) h hS
      (Q.face₄.posBasis h c₄) (Q.face₂.posBasis h c₂) (Q.face₀.posBasis h c₀)
      (Q.face₃.dualFamily h S c₃) (Q.face₁.dualFamily h S c₁))
    exact congr (congr (congr (congr (congrArg _ ((Φ₃.vec_ofTet Q'.face₄ _).1.trans x₃))
      ((Φ₁.vec_ofTet Q'.face₂ _).1.trans x₁)) ((stdFrame _ h S).vec_ofTet Q'.face₀ c₄).1)
      ((Φ₂.vec_ofTet Q'.face₃ _).2.trans y₂)) ((Φ₀.vec_ofTet Q'.face₁ _).2.trans y₀)
  · rw [decide_eq_false (show ¬(-1 : ℤˣ) = 1 by decide)]
    simp only [symbolAt, Matrix.cons_val]
    refine Eq.trans ?_ (Reorder.negValue_rot S Q.t₀₁₂.1 Q.t₁₂₃.1 Q.t₀₁₃.1 Q.t₀₂₃.1
      (rotTriIso S Q.t₀₁₄.1) (rotTriIso S Q.t₀₂₄.1) (rotTriIso S Q.t₀₃₄.1)
      (rotTriIso S Q.t₁₂₄.1) (rotTriIso S Q.t₁₃₄.1) (rotTriIso S Q.t₂₃₄.1) h hS
      (Q.face₁.posBasis h c₁) (Q.face₃.posBasis h c₃) (Q.face₀.dualFamily h S c₀)
      (Q.face₂.dualFamily h S c₂) (Q.face₄.dualFamily h S c₄))
    exact congr (congr (congr (congr (congrArg _ ((Φ₀.vec_ofTet Q'.face₁ _).1.trans x₀))
      ((Φ₂.vec_ofTet Q'.face₃ _).1.trans x₂)) ((stdFrame _ h S).vec_ofTet Q'.face₀ c₄).2)
      ((Φ₁.vec_ofTet Q'.face₂ _).2.trans y₁)) ((Φ₃.vec_ofTet Q'.face₄ _).2.trans y₃)

/-- The label and the vectors of a tetrahedron at the last vertex after the rotation. -/
theorem rot_face {Φ : Finset (Fin (n + 2)) → Frame h S ((rotTwist h hS).palette ω)}
    (hΦ : (rotTetTwist hS R).IsAdapted Φ) {f : Finset (Fin (n + 2)) → Label ω k}
    (p q r : Fin (n + 2)) (τ : TetLabel ω) (i : Fin (Module.finrank k (τ.left ⟶ τ.right)))
    (hl : f {p, q, r, Fin.last (n + 1)} = .ofTet τ i)
    (hfit : FitsTet R {p, q, r, Fin.last (n + 1)} τ) :
    (rotTetTwist hS R).push f {0, finRotate _ p, finRotate _ q, finRotate _ r} =
        Label.ofTet (ω := (rotTwist h hS).palette ω) (k := k) ((rotTetTwist hS R).tet τ)
          (Fin.cast ((rotTetTwist hS R).finrank_tet τ) i) ∧
      (Φ {0, finRotate _ p, finRotate _ q, finRotate _ r}).basis ((rotTetTwist hS R).tet τ)
          (Fin.cast ((rotTetTwist hS R).finrank_tet τ) i) =
        (rotTetTwist hS R).pos τ (τ.dualFamily h S i) ∧
      (Φ {0, finRotate _ p, finRotate _ q, finRotate _ r}).dual ((rotTetTwist hS R).tet τ)
          (Fin.cast ((rotTetTwist hS R).finrank_tet τ) i) =
        (rotTetTwist hS R).neg τ (τ.posBasis h i) := by
  have hm : (rotPattern h hS n).moved {p, q, r, Fin.last (n + 1)} := by simp [rotPattern]
  have e : ({p, q, r, Fin.last (n + 1)} : Finset (Fin (n + 2))).image (rotPattern h hS n).perm =
      {0, finRotate _ p, finRotate _ q, finRotate _ r} := by
    ext v
    simp [rotPattern]
    tauto
  have hb := hΦ.basis hm hfit i
  have hd := hΦ.dual hm hfit i
  rw [e] at hb hd
  refine ⟨?_, hb, hd⟩
  rw [← e]
  refine (congrArg (fun u => (rotTetTwist hS R).label u (f u))
    ((rotPattern h hS n).image_symm_image _)).trans ?_
  rw [hl]
  exact (rotTetTwist hS R).label_of_moved hm τ i

variable (h) in
include hS in
/-- **Moving the last vertex to the front is a relabelling.** -/
theorem isRelabelling_finRotate (n : ℕ) : IsRelabelling h S (finRotate (n + 2)) := by
  intro ρ R hR
  refine ⟨_, (rotPattern h hS n).choice R, (rotPattern h hS n).isComplete_choice hR,
    fun F Sp σ hF f₀ f₁ => (rotTetTwist hS R).complexSum_eq hR hS ?_ Sp hF f₀ f₁⟩
  intro Φ hΦ σ f a b c d e hab hbc hcd hde hm Q c₀ c₁ c₂ c₃ c₄ l₀ l₁ l₂ l₃ l₄ r₀ r₁ r₂ r₃ _
  obtain rfl := eq_last (z := e) (fun v hv => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;>
      simp [hde.le, (hcd.trans hde).le, (hbc.trans (hcd.trans hde)).le,
        (hab.trans (hbc.trans (hcd.trans hde))).le]) hm
  have hd := hde.ne
  have hc := (hcd.trans hde).ne
  have hb := (hbc.trans (hcd.trans hde)).ne
  have ha := (hab.trans (hbc.trans (hcd.trans hde))).ne
  obtain ⟨ha₀, hab'⟩ := finRotate_lt_finRotate hab hb
  have hbc' := (finRotate_lt_finRotate hbc hc).2
  have hcd' := (finRotate_lt_finRotate hcd hd).2
  set π := finRotate (n + 2)
  set s : Finset (Fin (n + 2)) := {a, b, c, d, Fin.last (n + 1)}
  have himg : s.image π = {0, π a, π b, π c, π d} := by
    ext v
    simp [s, π]
    tauto
  have hsign : permSign π s = 1 := permSign_finRotate hab hbc hcd hde
  -- the faces after the rotation
  let Θ := rotTetTwist (h := h) hS R
  let T := rotTwist h hS
  have hpush : ∀ t, Θ.push f (t.image π) = Θ.label t (f t) := fun t =>
    congrArg (fun u => Θ.label u (f u)) ((rotPattern h hS n).image_symm_image t)
  have p₄ : Θ.push f {π a, π b, π c, π d} = .ofTet (Q.face₄.map (T.le_palette ρ)) c₄ ∧
      Φ {π a, π b, π c, π d} = stdFrame _ h S := by
    have e : ({a, b, c, d} : Finset (Fin (n + 2))).image π = {π a, π b, π c, π d} := by simp
    have hn : ¬(rotPattern h hS n).moved {a, b, c, d} := by
      simp [rotPattern, ha.symm, hb.symm, hc.symm, hd.symm]
    refine ⟨?_, e ▸ hΦ.std hn⟩
    rw [← e, hpush, l₄, Θ.label_of_not_moved hn]
  obtain ⟨q₀, x₀, y₀⟩ := rot_face hS R hΦ b c d _ c₀ l₀ r₀
  obtain ⟨q₁, x₁, y₁⟩ := rot_face hS R hΦ a c d _ c₁ l₁ r₁
  obtain ⟨q₂, x₂, y₂⟩ := rot_face hS R hΦ a b d _ c₂ l₂ r₂
  obtain ⟨q₃, x₃, y₃⟩ := rot_face hS R hΦ a b c _ c₃ l₃ r₃
  have hσ := relabelSign_image π σ s
  rw [hsign, one_mul, himg] at hσ
  change weightWith h S _ Φ (relabelSign π σ) (Θ.push f) (s.image π) = _
  rw [himg, weightWith_five h S _ _ Φ ha₀ hab' hbc' hcd', hσ, p₄.1, p₄.2, q₀, q₁, q₂, q₃]
  exact pentWeightWith_rot hS R (σ s) Q c₀ c₁ c₂ c₃ c₄ _ _ _ _ x₀ y₀ x₁ y₁ x₂ y₂ x₃ y₃

end DouglasReutter.Locality
