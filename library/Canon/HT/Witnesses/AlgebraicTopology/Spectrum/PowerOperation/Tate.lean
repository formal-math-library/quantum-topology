import Canon.AlgebraicTopology.Spectrum.PowerOperation.Tate
import Canon.AlgebraicTopology.Spectrum.PowerOperation.Tate.WittNorm
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.AlgebraicTopology.ModelCategory.Instances

namespace HT.Witnesses.AlgebraicTopology.Spectrum.PowerOperation.Tate

/-- The cyclic group `C₂`. -/
abbrev C₂ : Type := Multiplicative (ZMod 2)

/-- The regular representation `ρ_reg = ∑_g g` in `ℤ[C₂] = R(C₂)`. -/
noncomputable def regular : MonoidAlgebra ℤ C₂ := ∑ g : C₂, MonoidAlgebra.single g 1

/-- The augmentation `ℤ[C₂] → ℤ`, the dimension of a virtual representation. -/
noncomputable def augmentation : MonoidAlgebra ℤ C₂ →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ C₂ 1).toRingHom

/-- `ρ_reg · g = ρ_reg`, scaled. -/
theorem regular_mul_single (g : C₂) (r : ℤ) :
    regular * MonoidAlgebra.single g r = r • regular := by
  simp only [regular, Finset.sum_mul, MonoidAlgebra.single_mul_single, one_mul, Finset.smul_sum,
    MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun _ => rfl

/-- `ρ_reg · b = dim(b) · ρ_reg` (`ρ_reg ⊗ V ≅ ρ_reg^{dim V}`). -/
theorem regular_mul (b : MonoidAlgebra ℤ C₂) : regular * b = augmentation b • regular := by
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, hx, hy, map_add, add_smul]
  | single g r =>
    rw [regular_mul_single]
    simp [augmentation, MonoidAlgebra.lift_single]

/-- Model: the transfer (induction) `ℤ = R(1) → R(C₂) = ℤ[C₂]`, `n ↦ n · ρ_reg`, with restriction
the augmentation `ℤ[C₂] → ℤ`; reciprocity is Frobenius reciprocity `Ind(a · Res b) = Ind(a) · b`.
This is the transfer along `EC₂ → BC₂` in equivariant `K`-theory, `K⁰_{C₂}(pt) = R(C₂)`. -/
noncomputable def inductionTransfer : TransferData ℤ (MonoidAlgebra ℤ C₂) where
  restrict := augmentation
  transfer := zmultiplesHom _ regular
  transfer_mul_restrict a b := by
    simp only [zmultiplesHom_apply, smul_mul_assoc, regular_mul, smul_smul]

/-- Non-degeneracy of `inductionTransfer`: `tr(1) = ρ_reg` has dimension `2 = |C₂|`, so the
transfer ideal is a proper ideal (`restrict ∘ transfer = 2`, not a unit in `ℤ`). -/
theorem inductionTransfer_nondegenerate :
    inductionTransfer.restrict (inductionTransfer.transfer 1) = 2 ∧
      inductionTransfer.transferIdeal ≠ ⊤ := by
  have h : ∀ a, inductionTransfer.restrict (inductionTransfer.transfer a) = 2 * a := fun a => by
    show augmentation (a • regular) = 2 * a
    simp [augmentation, regular, MonoidAlgebra.lift_single, mul_comm]
  refine ⟨by simpa using h 1, fun htop => ?_⟩
  obtain ⟨a, ha⟩ := (Ideal.eq_top_iff_one _).1 htop
  have := congrArg inductionTransfer.restrict ha
  rw [h, map_one] at this
  omega

noncomputable section
open CategoryTheory Simplicial SSet

universe u

section GroupNerve

variable {G : Type u} [Group G]

/-- The potential of a simplex of `BG`, the arrows out of the vertex `0`. -/
def pot {n : ℕ} (x : ComposableArrows (SingleObj G) n) (k : Fin (n + 1)) : G :=
  x.map (homOfLE (Fin.zero_le k))

/-- The arrow `k → l` of a simplex of `BG`, `p_l p_k⁻¹` (for any `k`, `l`). -/
def rel {n : ℕ} (x : ComposableArrows (SingleObj G) n) (k l : Fin (n + 1)) : G :=
  pot x l * (pot x k)⁻¹

theorem map_eq_pot {n : ℕ} (x : ComposableArrows (SingleObj G) n) {k l : Fin (n + 1)}
    (h : k ≤ l) : (x.map (homOfLE h) : G) = pot x l * (pot x k)⁻¹ := by
  have e : x.map (homOfLE (Fin.zero_le l)) =
      x.map (homOfLE (Fin.zero_le k)) ≫ x.map (homOfLE h) := by
    rw [← CategoryTheory.Functor.map_comp]; rfl
  change _ = x.map (homOfLE (Fin.zero_le l)) * _
  rw [e, SingleObj.comp_as_mul, pot, mul_inv_cancel_right]

theorem pot_zero {n : ℕ} (x : ComposableArrows (SingleObj G) n) : pot x 0 = 1 :=
  x.map_id 0

theorem ext_pot {n : ℕ} {x y : ComposableArrows (SingleObj G) n} (h : ∀ k, pot x k = pot y k) :
    x = y :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun k l f => by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    obtain ⟨⟨hkl⟩⟩ := f
    exact (map_eq_pot x hkl).trans ((congrArg₂ _ (h l) (congrArg _ (h k))).trans
      (map_eq_pot y hkl).symm)

theorem ext_rel {n : ℕ} {x y : ComposableArrows (SingleObj G) n}
    (h : ∀ k l, rel x k l = rel y k l) : x = y :=
  ext_pot fun k => by simpa [rel, pot_zero] using h 0 k

/-- The simplex of `BG` with vertex potentials `a`. -/
def mkPot {n : ℕ} (a : Fin (n + 1) → G) : ComposableArrows (SingleObj G) n where
  obj _ := SingleObj.star G
  map {k l} _ := (a l * (a k)⁻¹ : G)
  map_id k := mul_inv_cancel (a k)
  map_comp {k l r} _ _ := by
    change a r * (a k)⁻¹ = a r * (a l)⁻¹ * (a l * (a k)⁻¹)
    rw [mul_assoc, inv_mul_cancel_left]

theorem rel_mkPot {n : ℕ} (a : Fin (n + 1) → G) (k l : Fin (n + 1)) :
    rel (mkPot a) k l = a l * (a k)⁻¹ := by
  change a l * (a 0)⁻¹ * (a k * (a 0)⁻¹)⁻¹ = _
  group

theorem rel_δ {n : ℕ} (x : (nerve (SingleObj G)) _⦋n + 1⦌) (j : Fin (n + 2))
    (k l : Fin (n + 1)) :
    rel ((nerve (SingleObj G)).δ j x) k l = rel x (j.succAbove k) (j.succAbove l) := by
  have hp (m : Fin (n + 1)) : pot ((nerve (SingleObj G)).δ j x) m =
      pot x (j.succAbove m) * (pot x (j.succAbove 0))⁻¹ :=
    map_eq_pot x ((Fin.strictMono_succAbove j).monotone (Fin.zero_le m))
  simp only [rel, hp]
  group

/-- Two faces `j < k` of a horn share the vertices outside `{j, k}`. -/
theorem exists_common {n : ℕ} {j k : Fin (n + 3)} (hjk : j < k) {u' u'' : Fin (n + 2)}
    (h : j.succAbove u' = k.succAbove u'') :
    ∃ a : Fin (n + 1), (k.pred (Fin.ne_zero_of_lt hjk)).succAbove a = u' ∧
      (j.castPred (Fin.ne_last_of_lt hjk)).succAbove a = u'' := by
  have hJK : j.castPred (Fin.ne_last_of_lt hjk) ≤ k.pred (Fin.ne_zero_of_lt hjk) := by
    rw [Fin.le_def]; simp only [Fin.coe_castPred, Fin.val_pred]
    have := Fin.lt_def.mp hjk; omega
  have key (a : Fin (n + 1)) := congrArg (fun f => f.toOrderHom a)
    (SimplexCategory.δ_comp_δ hJK)
  have hne : u' ≠ k.pred (Fin.ne_zero_of_lt hjk) := by
    rintro rfl
    rw [Fin.succAbove_pred_of_lt _ _ hjk] at h
    exact Fin.succAbove_ne k u'' h.symm
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hne
  refine ⟨a, ha, Fin.succAbove_right_injective (p := k) ?_⟩
  have := key a
  simp only [Fin.succ_pred, Fin.castSucc_castPred] at this
  change k.succAbove ((j.castPred _).succAbove a) = j.succAbove ((k.pred _).succAbove a)
    at this
  rw [this, ha, h]

variable {n : ℕ} {i : Fin (n + 3)} {x : ∀ j : Fin (n + 3), j ≠ i → (nerve (SingleObj G)) _⦋n + 1⦌}

/-- Compatible faces agree on the edges they share. -/
theorem rel_faces_eq
    (hx : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
      (nerve (SingleObj G)).δ (k.pred (Fin.ne_zero_of_lt hjk)) (x j hj) =
        (nerve (SingleObj G)).δ (j.castPred (Fin.ne_last_of_lt hjk)) (x k hk))
    {j k : Fin (n + 3)} (hj : j ≠ i) (hk : k ≠ i) {u' v' u'' v'' : Fin (n + 2)}
    (hu : j.succAbove u' = k.succAbove u'') (hv : j.succAbove v' = k.succAbove v'') :
    rel (x j hj) u' v' = rel (x k hk) u'' v'' := by
  have main : ∀ {j k : Fin (n + 3)} (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k)
      {u' v' u'' v'' : Fin (n + 2)}, j.succAbove u' = k.succAbove u'' →
      j.succAbove v' = k.succAbove v'' → rel (x j hj) u' v' = rel (x k hk) u'' v'' := by
    intro j k hj hk hjk u' v' u'' v'' hu hv
    obtain ⟨a, ha₁, ha₂⟩ := exists_common hjk hu
    obtain ⟨b, hb₁, hb₂⟩ := exists_common hjk hv
    have := congrArg (fun z => rel z a b) (hx j k hj hk hjk)
    simp only [rel_δ, ha₁, ha₂, hb₁, hb₂] at this
    exact this
  rcases lt_trichotomy j k with h | rfl | h
  · exact main hj hk h hu hv
  · rw [Fin.succAbove_right_injective hu, Fin.succAbove_right_injective hv]
  · exact (main hk hj h hu.symm hv.symm).symm

/-- In `Fin (n + 3)` any two elements miss a third. -/
theorem exists_ne_ne (a b : Fin (n + 3)) : ∃ j, j ≠ a ∧ j ≠ b := by
  by_contra h
  push Not at h
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨1, by omega⟩
  have h2 := h ⟨2, by omega⟩
  simp only [ne_eq, Fin.ext_iff] at h0 h1 h2
  omega

/-- The preimage of `u ≠ j` under `δ_j`. -/
def preIdx {j u : Fin (n + 3)} (h : u ≠ j) : Fin (n + 2) := (Fin.exists_succAbove_eq h).choose

theorem succAbove_pre {j u : Fin (n + 3)} (h : u ≠ j) : j.succAbove (preIdx h) = u :=
  (Fin.exists_succAbove_eq h).choose_spec

/-- A face `j ∉ {i, v}`. -/
def face (i v : Fin (n + 3)) : Fin (n + 3) := (exists_ne_ne i v).choose

theorem face_ne (i v : Fin (n + 3)) : face i v ≠ i ∧ face i v ≠ v :=
  (exists_ne_ne i v).choose_spec

/-- The potential of the filler, `v ↦ g_{i → v}`. -/
def fillPot (x : ∀ j : Fin (n + 3), j ≠ i → (nerve (SingleObj G)) _⦋n + 1⦌)
    (v : Fin (n + 3)) : G :=
  rel (x (face i v) (face_ne i v).1) (preIdx (face_ne i v).1.symm) (preIdx (face_ne i v).2.symm)

theorem horn_fill
    (hx : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
      (nerve (SingleObj G)).δ (k.pred (Fin.ne_zero_of_lt hjk)) (x j hj) =
        (nerve (SingleObj G)).δ (j.castPred (Fin.ne_last_of_lt hjk)) (x k hk))
    (j : Fin (n + 3)) (hj : j ≠ i) :
    (nerve (SingleObj G)).δ j (mkPot (fillPot x)) = x j hj := by
  apply ext_rel
  intro u' v'
  have e (w' : Fin (n + 2)) : fillPot x (j.succAbove w') = rel (x j hj) (preIdx hj.symm) w' :=
    rel_faces_eq hx _ hj ((succAbove_pre _).trans (succAbove_pre hj.symm).symm)
      ((succAbove_pre _).trans rfl)
  refine (rel_δ (n := n + 1) (mkPot (fillPot x)) j u' v').trans ?_
  rw [rel_mkPot, e, e]
  simp only [rel]
  group

/-- `BG = N(SingleObj G)` is a Kan complex for every group `G`. -/
theorem kanComplex_nerve_singleObj (G : Type u) [Group G] : KanComplex (nerve (SingleObj G)) := by
  rw [KanComplex.iff]
  intro n i f hf
  rcases n with _ | n
  · refine ⟨yonedaEquiv.symm (mkPot fun _ => (1 : G)), fun j hj => ?_⟩
    apply SSet.yonedaEquiv.injective
    apply ext_pot
    intro k
    have hk : k = 0 := Subsingleton.elim (α := Fin 1) _ _
    subst hk
    exact (pot_zero _).trans (pot_zero _).symm
  · refine ⟨yonedaEquiv.symm (mkPot (fillPot (i := i) fun j hj => yonedaEquiv (f j hj))),
      fun j hj => ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp]
    erw [Equiv.apply_symm_apply]
    refine horn_fill (fun j k hj hk hjk => ?_) j hj
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
    exact congrArg _ (hf j k hj hk hjk)

end GroupNerve

end

noncomputable section Zero

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  SSet Bicategory

/-- Faces commute with maps of simplicial sets. -/
theorem faceOf_app {A B : SSet.{0}} (f : A ⟶ B) {n : ℕ} (i : Fin (n + 2)) (x : A _⦋n + 1⦌) :
    faceOf i (f.app _ x) = f.app _ (faceOf i x) :=
  (NatTrans.naturality_apply f (SimplexCategory.δ i).op x).symm

/-- Evaluating `curry g : Y ⟶ Fun(K, Z)` at a vertex `v` of `K` is `g` at `(v, -)`. -/
theorem curry_comp_evalAt {K Y Z : SSet.{0}} (g : K ⊗ Y ⟶ Z) (v : K _⦋0⦌) :
    curry g ≫ evalAt Z v = lift (const v) (𝟙 Y) ≫ g := by
  rw [evalAt, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
    ← Category.id_comp (curry g), ← lift_whiskerLeft, Category.assoc,
    whiskerLeft_curry_ihom_ev_app]

/-- The hom-categories of the homotopy 2-category `QCat`. -/
local instance homCategoryQCatZero (a b : QCat.{0}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

/-- `Y` is subterminal: any two maps into `Y` agree. -/
def Subterminal (Y : SSet.{0}) : Prop := ∀ ⦃Z : SSet.{0}⦄ (a b : Z ⟶ Y), a = b

theorem sub_point : Subterminal (Δ[0] : SSet.{0}) :=
  fun _ a b => stdSimplex.isTerminalObj₀.hom_ext a b

theorem sub_ihom {A Y : SSet.{0}} (hY : Subterminal Y) : Subterminal ((ihom A).obj Y) :=
  fun _ _ _ => uncurry_injective (hY _ _)

theorem sub_tensor {A B : SSet.{0}} (hA : Subterminal A) (hB : Subterminal B) :
    Subterminal (A ⊗ B) :=
  fun _ _ _ => CartesianMonoidalCategory.hom_ext _ _ (hA _ _) (hB _ _)

theorem sub_pullback {A B C : SSet.{0}} {f : A ⟶ C} {g : B ⟶ C} (hA : Subterminal A)
    (hB : Subterminal B) : Subterminal (pullback f g) :=
  fun _ _ _ => pullback.hom_ext (hA _ _) (hB _ _)

/-- The constant vertex of `Fun(A, Y)` at a point of `Y`. -/
def ptIhom {A Y : SSet.{0}} (p : Δ[0] ⟶ Y) : Δ[0] ⟶ (ihom A).obj Y :=
  curry (stdSimplex.isTerminalObj₀.from _ ≫ p)

/-- The `n`-simplex of a pointed simplicial set at its point. -/
def ptSimplex {Y : SSet.{0}} (p : Δ[0] ⟶ Y) (n : ℕ) : Y _⦋n⦌ :=
  SSet.yonedaEquiv (stdSimplex.isTerminalObj₀.from Δ[n] ≫ p)

theorem triv {Y : SSet.{0}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y) :
    trivialFibrations (toUnit Y) := by
  intro A B i _
  exact ⟨fun {_ _} _ =>
    ⟨⟨⟨stdSimplex.isTerminalObj₀.from B ≫ p, hY _ _, toUnit_unique _ _⟩⟩⟩⟩

theorem terminal_initial {Y : SSet.{0}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y) (v : Y _⦋0⦌) :
    IsHomTerminal Y v ∧ IsHomInitial Y v := by
  have hs (v w : Y _⦋0⦌) : Subterminal (homSpace Y v w) := by
    unfold homSpace; exact sub_pullback (sub_ihom hY) sub_point
  have pt (v w : Y _⦋0⦌) : Δ[0] ⟶ homSpace Y v w := by
    unfold homSpace; exact pullback.lift (ptIhom p) (𝟙 _) (sub_tensor hY hY _ _)
  exact ⟨fun w => triv (hs w v) (pt w v), fun w => triv (hs v w) (pt v w)⟩

theorem simplex_eq' {X : SSet.{0}} (hX : Subterminal X) {n : ℕ} (a b : X _⦋n⦌) : a = b :=
  SSet.yonedaEquiv.symm.injective (hX _ _)

theorem isZeroVertex_of_subterminal {Y : SSet.{0}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y)
    (v : Y _⦋0⦌) : IsZeroVertex Y v :=
  ⟨(terminal_initial hY p v).2, (terminal_initial hY p v).1⟩

theorem isPullbackSquare_of_subterminal {Y : SSet.{0}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y)
    {x'' x y'' y : Y _⦋0⦌} {f'' : Edge x'' y''} {g : Edge y'' y} {g'' : Edge x'' x}
    {f : Edge x y} {h : Edge x'' y} (τ₁ : Edge.CompStruct f'' g h)
    (τ₂ : Edge.CompStruct g'' f h) : IsPullbackSquare τ₁ τ₂ := by
  have hs : Subterminal (coneSpace (hornCospan f g)) :=
    sub_pullback (sub_ihom (sub_ihom hY)) hY
  have pt : Δ[0] ⟶ coneSpace (hornCospan f g) := pullback.lift (ptIhom (ptIhom p)) p
    (sub_tensor (sub_ihom (sub_ihom hY)) (sub_ihom (sub_ihom hY)) _ _)
  exact ⟨SSet.yonedaEquiv pt, simplex_eq' hY _ _, simplex_eq' hY _ _,
    simplex_eq' hY _ _, simplex_eq' hY _ _, (terminal_initial hs pt _).1⟩

theorem isPushoutSquare_of_subterminal {Y : SSet.{0}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y)
    {x'' x y'' y : Y _⦋0⦌} {f'' : Edge x'' y''} {g : Edge y'' y} {g'' : Edge x'' x}
    {f : Edge x y} {h : Edge x'' y} (τ₁ : Edge.CompStruct f'' g h)
    (τ₂ : Edge.CompStruct g'' f h) : IsPushoutSquare τ₁ τ₂ := by
  have hs : Subterminal (coconeSpace (hornSpan g'' f'')) :=
    sub_pullback (sub_ihom (sub_ihom hY)) hY
  have pt : Δ[0] ⟶ coconeSpace (hornSpan g'' f'') := pullback.lift (ptIhom (ptIhom p)) p
    (sub_tensor (sub_ihom (sub_ihom hY)) (sub_ihom (sub_ihom hY)) _ _)
  exact ⟨SSet.yonedaEquiv pt, simplex_eq' hY _ _, simplex_eq' hY _ _,
    simplex_eq' hY _ _, simplex_eq' hY _ _, (terminal_initial hs pt _).2⟩

/-- A pointed subterminal simplicial set (a copy of `Δ⁰`) is a stable ∞-category. -/
theorem isStableCategory_of_subterminal {Y : SSet.{0}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y) :
    IsStableCategory Y where
  quasicategory := ⟨fun _ _ _ _ _ => ⟨stdSimplex.isTerminalObj₀.from _ ≫ p, hY _ _⟩⟩
  exists_zero := ⟨SSet.yonedaEquiv p, isZeroVertex_of_subterminal hY p _⟩
  exists_fiber := fun ⦃x _⦄ f => ⟨x, x, .id x, f, .id x, f, .idComp f, .idComp f,
    isZeroVertex_of_subterminal hY p _, isPullbackSquare_of_subterminal hY p _ _⟩
  exists_cofiber := fun ⦃x'' x⦄ g'' => ⟨x'', x, .id x'', g'', .id x, g'', .idComp g'',
    .compId g'', isZeroVertex_of_subterminal hY p _, isPushoutSquare_of_subterminal hY p _ _⟩
  pullback_iff_pushout := fun ⦃_ _ _ _⦄ ⦃_ _ _ _ _⦄ τ₁ τ₂ _ =>
    iff_of_true (isPullbackSquare_of_subterminal hY p τ₁ τ₂)
      (isPushoutSquare_of_subterminal hY p τ₁ τ₂)

/-- A pointed subterminal simplicial set is terminal. -/
def isTerminalOfSubterminal {Y : SSet.{0}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y) :
    IsTerminal Y :=
  IsTerminal.ofUniqueHom (fun Z => stdSimplex.isTerminalObj₀.from Z ≫ p) (fun _ _ => hY _ _)

/-- The underlying ∞-category of `q` lies over `⟨1⟩`. -/
theorem underlyingι_comp_proj {O : SSet.{0}} (q : O ⟶ finPointedNerve.{0}) {A : SSet.{0}}
    (g : A ⟶ underlyingCategory q) : g ≫ underlyingι q ≫ q = const (finStarVertex 1) := by
  rw [underlyingι, pullback.condition, comp_const, comp_const]

/-- The underlying ∞-category of the unit lies over `⟨1⟩`. -/
theorem underlyingι_id {A : SSet.{0}} (g : A ⟶ underlyingCategory (𝟙 finPointedNerve.{0})) :
    g ≫ underlyingι _ = const (finStarVertex 1) := by
  simpa only [Category.comp_id] using underlyingι_comp_proj (𝟙 finPointedNerve.{0}) g

/-- The underlying ∞-category of the unit `𝟙 : N(Fin∗) ⟶ N(Fin∗)` is a point. -/
theorem subterminal_underlying_id : Subterminal (underlyingCategory (𝟙 finPointedNerve.{0})) :=
  fun _ a b => pullback.hom_ext ((underlyingι_id a).trans (underlyingι_id b).symm) (sub_point _ _)

/-- The object `⟨1⟩` of the underlying ∞-category of the unit. -/
def underlyingPoint : Δ[0] ⟶ underlyingCategory (𝟙 finPointedNerve.{0}) :=
  pullback.lift (const (finStarVertex 1)) (𝟙 _) (by rw [Category.comp_id, Category.id_comp])

/-- The underlying ∞-category of the unit is a quasi-category. -/
instance quasicategory_underlying_id : (underlyingCategory (𝟙 finPointedNerve.{0})).Quasicategory :=
  (isStableCategory_of_subterminal subterminal_underlying_id underlyingPoint).quasicategory

/-- The underlying ∞-category of the unit is terminal. -/
def isTerminalUnderlyingId : IsTerminal (underlyingCategory (𝟙 finPointedNerve.{0})) :=
  isTerminalOfSubterminal subterminal_underlying_id underlyingPoint

/-- Every edge is `𝟙`-coCartesian. -/
theorem isCocartesianEdge_id {X : SSet.{0}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e :=
  fun _ _ τ _ sq =>
    ⟨⟨{ l := τ
        fac_left := by simpa only [Category.comp_id] using sq.w.symm
        fac_right := by simp only [Category.comp_id] }⟩⟩

/-- A product of terminal simplicial sets is terminal. -/
def isTerminalTensor' {X Y : SSet.{0}} (hX : IsTerminal X) (hY : IsTerminal Y) :
    IsTerminal (X ⊗ Y) :=
  IsTerminal.ofUniqueHom (fun T => lift (hX.from T) (hY.from T))
    (fun _ _ => CartesianMonoidalCategory.hom_ext _ _ (hX.hom_ext _ _) (hY.hom_ext _ _))

/-- An exponential of a terminal simplicial set is terminal. -/
def isTerminalIhom' (A : SSet.{0}) {X : SSet.{0}} (hX : IsTerminal X) :
    IsTerminal ((ihom A).obj X) :=
  IsTerminal.ofUniqueHom (fun _ => curry (hX.from _))
    (fun _ _ => uncurry_injective (hX.hom_ext _ _))

theorem isIso_of_isTerminal' {X Y : SSet.{0}} (hX : IsTerminal X) (hY : IsTerminal Y)
    (f : X ⟶ Y) : IsIso f :=
  ⟨⟨hX.from _, hX.hom_ext _ _, hY.hom_ext _ _⟩⟩

/-- The simplices of `BG` for a subsingleton `G` are unique. -/
instance subsingleton_nerve_obj (G : Type) [Group G] [Subsingleton G]
    (n : SimplexCategoryᵒᵖ) : Subsingleton ((nerve (SingleObj G)).obj n) :=
  ⟨fun _ _ => CategoryTheory.Functor.ext (fun _ => rfl)
    (fun _ _ _ => Subsingleton.elim (α := G) _ _)⟩

/-- `BG` is terminal for a subsingleton `G`. -/
def isTerminalNerve (G : Type) [Group G] [Subsingleton G] :
    IsTerminal (nerve (SingleObj G)) :=
  IsTerminal.ofUniqueHom
    (fun _ => { app := fun _ => ↾fun _ => (Functor.const _).obj (SingleObj.star G)
                naturality := fun _ _ _ => by ext; exact Subsingleton.elim _ _ })
    (fun _ _ => by ext; exact Subsingleton.elim _ _)

theorem subsingleton_hom_hoFunctor_of_isTerminal {T : SSet.{0}} (hT : IsTerminal T)
    (a b : hoFunctor.obj T) : Subsingleton (a ⟶ b) :=
  ⟨fun _ _ => (Cat.equivOfIso (hoFunctor.mapIso
    (hT.uniqueUpToIso stdSimplex.isTerminalObj₀))).functor.map_injective
    (@Subsingleton.elim _ (IsDiscrete.subsingleton
      (C := ((truncation 2).obj Δ[0]).HomotopyCategory) _ _) _ _)⟩

theorem hom_eq_of_isTerminal {A B : QCat.{0}} (hB : IsTerminal B.obj) (f g : A ⟶ B) : f = g :=
  ObjectProperty.hom_ext _ (hB.hom_ext _ _)

theorem subsingleton_twoCell_of_isTerminal {A B : QCat.{0}} (hB : IsTerminal B.obj)
    (f g : A ⟶ B) : Subsingleton (f ⟶ g) :=
  ⟨fun a b => CatEnrichedOrdinary.Hom.ext a b (@Subsingleton.elim _
    (subsingleton_hom_hoFunctor_of_isTerminal (isTerminalIhom' A.obj hB) _ _) _ _)⟩

open SimplicialObject.Truncated in
theorem isHomotopyClassOf_id {A B : QCat.{0}} (f : A ⟶ B) :
    IsHomotopyClassOf (𝟙 f) (fst A.obj Δ[1] ≫ f.hom) := by
  refine ⟨(CatEnrichedOrdinary.homEquiv f).as.as, (CatEnrichedOrdinary.homEquiv f).as.as,
    Truncated.Edge.id _, ?_, ?_⟩
  · apply heq_of_eq
    simp only [Truncated.Edge.id]
    with_unfolding_all rfl
  · erw [Truncated.HomotopyCategory.homMk_id]
    exact heq_of_eq rfl

theorem isHomotopyClassOf_eqToHom {A B : QCat.{0}} {f g : A ⟶ B} (h : f = g) :
    IsHomotopyClassOf (eqToHom h) (fst A.obj Δ[1] ≫ f.hom) := by
  subst h
  exact isHomotopyClassOf_id f

/-- In a strict bicategory, mutually inverse 1-cells are adjoint. -/
def adjunctionOfEq {B : Type*} [Bicategory B] [Bicategory.Strict B] {a b : B} {f : a ⟶ b}
    {g : b ⟶ a} (h₁ : f ≫ g = 𝟙 a) (h₂ : g ≫ f = 𝟙 b) : f ⊣ g where
  unit := eqToHom h₁.symm
  counit := eqToHom h₂
  left_triangle := by
    simp only [leftZigzag, bicategoricalComp, Bicategory.eqToHom_whiskerRight,
      BicategoricalCoherence.assoc_iso, Strict.associator_eqToIso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, Iso.trans_hom,
      eqToIso.hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom, whiskerRight_comp, eqToIso.inv,
      Bicategory.id_whiskerRight, Category.assoc, eqToHom_naturality, Category.comp_id,
      eqToHom_trans, eqToHom_refl, Bicategory.whiskerLeft_eqToHom, Strict.leftUnitor_eqToIso,
      Strict.rightUnitor_eqToIso]
  right_triangle := by
    simp only [rightZigzag, bicategoricalComp, Bicategory.whiskerLeft_eqToHom,
      BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.whiskerRight_iso,
      BicategoricalCoherence.refl_iso, Strict.associator_eqToIso, Iso.trans_hom,
      Bicategory.whiskerRightIso_hom, Iso.refl_hom, whiskerRight_comp, eqToIso.inv,
      Bicategory.id_whiskerRight, eqToIso.hom, Category.assoc, eqToHom_naturality,
      Category.comp_id, eqToHom_trans, eqToHom_refl, Iso.symm_hom,
      Bicategory.eqToHom_whiskerRight, Strict.rightUnitor_eqToIso, Strict.leftUnitor_eqToIso]

/-- Adjoint 1-cells between quasi-categories with terminal underlying simplicial sets. -/
def adjunctionOfIsTerminal {A B : QCat.{0}} (hA : IsTerminal A.obj)
    (hB : IsTerminal B.obj) (f : A ⟶ B) (g : B ⟶ A) : Bicategory.Adjunction f g :=
  adjunctionOfEq (hom_eq_of_isTerminal hA _ _) (hom_eq_of_isTerminal hB _ _)

/-- Local systems valued in a terminal quasi-category form a point. -/
def isTerminalLocalSystems (Y : SSet.{0}) {C : QCat.{0}} (hC : IsTerminal C.obj) :
    IsTerminal (localSystems Y C).obj :=
  isTerminalIhom' Y hC

/-- `C_*(X; -)` and `C^*(X; -)` for a terminal `C`. -/
def zHomology (X : SSet.{0}) (C : QCat.{0}) (hC : IsTerminal C.obj) :
    LocalSystemHomology X C where
  homology := ObjectProperty.homMk (hC.from _)
  cohomology := ObjectProperty.homMk (hC.from _)
  homologyAdj := adjunctionOfIsTerminal (isTerminalLocalSystems X hC) hC _ _
  cohomologyAdj := adjunctionOfIsTerminal hC (isTerminalLocalSystems X hC) _ _

/-- `f_!` and `f_*` for a terminal `C`. -/
def zPushforward {Y Z : SSet.{0}} (C : QCat.{0}) (hC : IsTerminal C.obj) (f : Y ⟶ Z) :
    LocalSystemPushforward f C where
  pushLeft := ObjectProperty.homMk ((isTerminalLocalSystems Z hC).from _)
  pushRight := ObjectProperty.homMk ((isTerminalLocalSystems Z hC).from _)
  leftAdj := adjunctionOfIsTerminal (isTerminalLocalSystems Y hC)
    (isTerminalLocalSystems Z hC) _ _
  rightAdj := adjunctionOfIsTerminal (isTerminalLocalSystems Z hC)
    (isTerminalLocalSystems Y hC) _ _

/-- `Y ×_* Y = Y × Y`. -/
def isLimitPullbackConeFstSnd (Y : SSet.{0}) :
    IsLimit (PullbackCone.mk (fst Y Y) (snd Y Y)
      (toUnit_unique (fst Y Y ≫ toUnit Y) (snd Y Y ≫ toUnit Y))) :=
  PullbackCone.IsLimit.mk _ (fun s => lift s.fst s.snd) (fun s => lift_fst _ _)
    (fun s => lift_snd _ _) (fun s m h₁ h₂ => CartesianMonoidalCategory.hom_ext _ _
      (by rw [lift_fst]; exact h₁) (by rw [lift_snd]; exact h₂))

theorem constLocalSystem_comp_localSystemEval (X : SSet.{0}) (C : QCat.{0}) (x : X _⦋0⦌) :
    constLocalSystem X C ≫ localSystemEval X C x = 𝟙 C := by
  apply ObjectProperty.hom_ext
  change curry (snd X C.obj) ≫ evalAt C.obj x = 𝟙 _
  rw [curry_comp_evalAt, lift_snd]

theorem localSystemEval_comp_constLocalSystem_of_isTerminal {T : SSet.{0}}
    (hT : IsTerminal T) (C : QCat.{0}) (v : T _⦋0⦌) :
    localSystemEval T C v ≫ constLocalSystem T C = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  change (lift (const v) (𝟙 _) ≫ (ihom.ev T).app C.obj) ≫ curry (snd T C.obj) = 𝟙 _
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev]
  erw [whiskerLeft_snd]
  rw [comp_lift_assoc, comp_const, Category.comp_id]
  conv_rhs => rw [← Category.id_comp ((ihom.ev T).app C.obj)]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · exact hT.hom_ext _ _
  · rw [lift_snd]; exact (Category.id_comp _).symm

theorem isLocalSystemPullback_constLocalSystem (X : SSet.{0}) (C : QCat.{0}) :
    IsLocalSystemPullback (toUnit X) (constLocalSystem X C) :=
  ⟨constLocalSystem (𝟙_ SSet.{0}) C,
    localSystemEval (𝟙_ SSet.{0}) C (SSet.yonedaEquiv (isTerminalTensorUnit.from Δ[0])),
    constLocalSystem_comp_localSystemEval _ C _,
    localSystemEval_comp_constLocalSystem_of_isTerminal isTerminalTensorUnit C _,
    by
      apply ObjectProperty.hom_ext
      change curry (snd (𝟙_ SSet.{0}) C.obj) ≫ (pre (toUnit X)).app C.obj = curry (snd X C.obj)
      rw [curry_pre_app, whiskerRight_snd]⟩

theorem isLocalSystemPullback_localSystemPullback {Y Z : SSet.{0}}
    (f : Y ⟶ Z) (C : QCat.{0}) : IsLocalSystemPullback f (localSystemPullback f C) :=
  ⟨𝟙 _, 𝟙 _, Category.id_comp _, Category.id_comp _, Category.id_comp _⟩

/-- The unit symmetric monoidal ∞-category: `𝟙 : N(Fin∗) ⟶ N(Fin∗)` is symmetric
monoidal. -/
theorem isSymmetricMonoidal_id :
    IsSymmetricMonoidalInfinityCategory (𝟙 finPointedNerve.{0}) := by
  refine ⟨⟨MorphismProperty.id_mem _ _,
    fun _ g hg => ⟨g, hg, rfl, isCocartesianEdge_id g⟩⟩,
    MorphismProperty.id_mem _ _, fun _ g _ hg => ⟨g, hg, rfl, isCocartesianEdge_id g⟩, ?_, ?_⟩
  · intro n x e _ _ k ω₀ σ τ₀ τ _ _ _ h₀ hσ hτ
    exact ⟨τ₀, by simpa using h₀, by simp,
      fun i => ⟨τ i, by simpa using hσ i, by simp, hτ i⟩⟩
  · intro n c hc
    exact ⟨finStarVertex n, fun i => finStarEdge (FinPointed.proj n i), rfl, fun i =>
      ⟨ULift.ext _ _ (ComposableArrows.ext₀ rfl),
        Eq.trans (b := finStarVertex 1) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
          (hc i).symm, rfl, isCocartesianEdge_id _⟩⟩

/-- Every map into a pointed subterminal simplicial set is exact. -/
theorem isExactFunctor_of_subterminal {X Y : SSet.{0}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y)
    (F : X ⟶ Y) : IsExactFunctor F :=
  ⟨fun _ _ => isZeroVertex_of_subterminal hY p _,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => isPushoutSquare_of_subterminal hY p _ _⟩

/-- Over the unit, the constant homotopy along `f` is a coCartesian transport. -/
theorem isCocartesianTransport_id {A : SSet.{0}} {m n : ℕ}
    (f : FinPointed.of m ⟶ FinPointed.of n) :
    IsCocartesianTransport (𝟙 finPointedNerve.{0}) (finStarEdge f)
      (const (X := A) (finStarVertex m)) (const (finStarVertex n))
      (snd _ _ ≫ yonedaEquiv.symm (finStarEdge f)) := by
  refine ⟨?_, ?_, Category.comp_id _, fun _ => isCocartesianEdge_id _⟩
  · rw [lift_snd_assoc, const_comp]
    congr 1
  · rw [lift_snd_assoc, const_comp]
    congr 1

/-- The tensor functor of the unit: `pair` is constant at `⟨2⟩`, `⊗` the projection.
-/
def unitTensorFunctor : TensorFunctor (𝟙 finPointedNerve.{0}) where
  pair := const (finStarVertex 2)
  tensor := fst _ _
  transport_fst := ⟨_, by
    rw [underlyingι_id]; exact isCocartesianTransport_id (FinPointed.proj 2 0)⟩
  transport_snd := ⟨_, by
    rw [underlyingι_id]; exact isCocartesianTransport_id (FinPointed.proj 2 1)⟩
  transport_tensor := ⟨_, by
    rw [underlyingι_id]
    exact isCocartesianTransport_id (FinPointed.ofPartial (m := 2) (n := 1) fun _ => some 0)⟩

/-- Inhabitant: the unit `𝟙 : N(Fin∗) ⟶ N(Fin∗)`, with underlying ∞-category a point (the
zero stable ∞-category), is stably symmetric monoidal. -/
theorem isStablySymmetricMonoidal_id : IsStablySymmetricMonoidal (𝟙 finPointedNerve.{0}) :=
  ⟨isSymmetricMonoidal_id, isStableCategory_of_subterminal subterminal_underlying_id
    underlyingPoint, unitTensorFunctor, fun _ =>
      ⟨isExactFunctor_of_subterminal subterminal_underlying_id underlyingPoint _,
        isExactFunctor_of_subterminal subterminal_underlying_id underlyingPoint _⟩⟩

/-- Evaluation at a vertex commutes with `Fun(Δ¹, f)`. -/
theorem map_evalAt {Y Z : SSet.{0}} (f : Y ⟶ Z) (v : Δ[1] _⦋0⦌) :
    (ihom Δ[1]).map f ≫ evalAt Z v = evalAt Y v ≫ f := by
  simp only [evalAt, Category.assoc]
  rw [← ihom.ev_naturality, ← Category.assoc, ← Category.assoc]
  congr 1

theorem curry_snd_evalAt' (Z : SSet.{0}) (v : Δ[1] _⦋0⦌) :
    curry (snd Δ[1] Z) ≫ evalAt Z v = 𝟙 Z := by
  rw [curry_comp_evalAt, lift_snd]

/-- The relative path space `P = Fun(Δ¹, Y) ×_{Fun(Δ¹, Z)} Z` of `f`. -/
abbrev relP {Y Z : SSet.{0}} (f : Y ⟶ Z) : SSet.{0} :=
  pullback ((ihom Δ[1]).map f) (curry (snd Δ[1] Z))

theorem relP_condition_aux {Y Z : SSet.{0}} (f : Y ⟶ Z) (v : Δ[1] _⦋0⦌) :
    pullback.fst ((ihom Δ[1]).map f) (curry (snd Δ[1] Z)) ≫ evalAt Y v ≫ f =
      pullback.snd ((ihom Δ[1]).map f) (curry (snd Δ[1] Z)) := by
  rw [← map_evalAt, ← Category.assoc, pullback.condition, Category.assoc, curry_snd_evalAt',
    Category.comp_id]

/-- The relative path fibration `e = (ev₀, ev₁) : P ⟶ Y ×_Z Y` of `f`. -/
def relE {Y Z : SSet.{0}} (f : Y ⟶ Z) : relP f ⟶ pullback f f :=
  pullback.lift (pullback.fst _ _ ≫ pathFibration Y ≫ fst Y Y)
    (pullback.fst _ _ ≫ pathFibration Y ≫ snd Y Y) (by
      simp only [pathFibration, lift_fst, lift_snd, Category.assoc]
      exact (relP_condition_aux f _).trans (relP_condition_aux f _).symm)

/-- `f` reaches a trivial fibration by iterating relative path fibrations. -/
inductive AmbiRec : ∀ {Y Z : SSet.{0}}, (Y ⟶ Z) → Prop
  /-- A trivial fibration. -/
  | base {Y Z : SSet.{0}} (f : Y ⟶ Z) : trivialFibrations f → AmbiRec f
  /-- A non-trivial fibration whose relative path fibration recurses. -/
  | next {Y Z : SSet.{0}} (f : Y ⟶ Z) : ¬ trivialFibrations f → AmbiRec (relE f) → AmbiRec f

/-- Over a pointed subterminal (zero) ∞-category every `μ` is the ambidexterity
transformation of an `f` reaching a trivial fibration by relative path fibrations. -/
theorem ambi_zero {C : QCat.{0}} (hC : Subterminal C.obj) (pt : Δ[0] ⟶ C.obj)
    {Y Z : SSet.{0}} {f : Y ⟶ Z} (hf : AmbiRec f) :
    ∀ (E : LocalSystemPushforward f C) (μ : E.pushRight ⟶ E.pushLeft),
      IsAmbidexterityTransformationAlong C f (localSystemPullback f C) E.leftAdj E.rightAdj μ := by
  have hCt := isTerminalOfSubterminal hC pt
  have hpt (Y : SSet.{0}) : IsTerminal (localSystems Y C).obj := isTerminalLocalSystems Y hCt
  induction hf with
  | base f h =>
    intro E μ
    exact .contractible _ _ _ _ _ (isLocalSystemPullback_localSystemPullback _ _) h
      (@Subsingleton.elim _ (subsingleton_twoCell_of_isTerminal (hpt _) _ _) _ _)
  | @next Y Z f h _ ih =>
    intro E μ
    exact .step _ _ _ _ _ (isLocalSystemPullback_localSystemPullback _ _) h
      (pullback f f) (pullback.fst _ _) (pullback.snd _ _) pullback.condition
      (pullbackIsPullback _ _) (relP f) (pullback.fst _ _) (pullback.snd _ _)
      pullback.condition (pullbackIsPullback _ _) (relE f) (pullback.lift_fst _ _ _)
      (pullback.lift_snd _ _ _) (zPushforward C hCt _)
      (eqToHom (hom_eq_of_isTerminal (hpt _) _ _)) (ih _ _)
      (eqToHom (hom_eq_of_isTerminal (hpt _) _ _))
      ((congrArg (IsHomotopyClassOf _) ((hpt _).hom_ext _ _)).mpr
        (isHomotopyClassOf_eqToHom _))
      (hom_eq_of_isTerminal (hpt _) _ _)
      (eqToHom (hom_eq_of_isTerminal (hpt _) _ _))
      (@Subsingleton.elim _ (subsingleton_twoCell_of_isTerminal (hpt _) _ _) _ _)
      ⟨@Subsingleton.elim _ (subsingleton_twoCell_of_isTerminal (hpt _) _ _) _ _,
        @Subsingleton.elim _ (subsingleton_twoCell_of_isTerminal (hpt _) _ _) _ _⟩

/-- For a monomorphism `g` the relative path fibration is an isomorphism (a path in `Y`
lying over a constant path of `Z` is constant). -/
theorem relE_isIso_of_mono {Y Z : SSet.{0}} (g : Y ⟶ Z) [Mono g] : IsIso (relE g) := by
  have hπ : pullback.fst g g = pullback.snd g g := by
    rw [← cancel_mono g]; exact pullback.condition
  have hc : curry (snd Δ[1] Y) ≫ (ihom Δ[1]).map g = g ≫ curry (snd Δ[1] Z) := by
    rw [← curry_natural_right, ← curry_natural_left, whiskerLeft_snd]
  let inv : pullback g g ⟶ relP g :=
    pullback.lift (pullback.fst _ _ ≫ curry (snd Δ[1] Y)) (pullback.fst _ _ ≫ g)
      (by rw [Category.assoc, hc, Category.assoc])
  have h0 : ∀ v : Δ[1] _⦋0⦌, curry (snd Δ[1] Y) ≫ evalAt Y v = 𝟙 Y := curry_snd_evalAt' Y
  have e0 : pathFibration Y ≫ fst Y Y = evalAt Y (stdSimplex.obj₀Equiv.symm 0) := lift_fst _ _
  refine ⟨inv, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.id_comp, Category.assoc, pullback.lift_fst]
      rw [← cancel_mono ((ihom Δ[1]).map g), Category.assoc, pullback.condition]
      simp only [relE, pullback.lift_fst_assoc, Category.assoc]
      rw [hc, ← relP_condition_aux g (stdSimplex.obj₀Equiv.symm 0), ← e0]
      simp only [Category.assoc]
    · rw [Category.id_comp, Category.assoc, pullback.lift_snd]
      simp only [relE, pullback.lift_fst_assoc, Category.assoc, pathFibration, lift_fst_assoc]
      exact relP_condition_aux g _
  · apply pullback.hom_ext
    · simp only [relE, inv, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        Category.id_comp, pathFibration, lift_fst]
      exact (congrArg (pullback.fst g g ≫ ·) (h0 _)).trans (Category.comp_id _)
    · simp only [relE, inv, Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc,
        Category.id_comp, pathFibration, lift_snd]
      exact ((congrArg (pullback.fst g g ≫ ·) (h0 _)).trans (Category.comp_id _)).trans hπ

/-- A monomorphism that is not a trivial fibration, followed by a trivial fibration. -/
theorem ambiRec_of_mono {Y Z : SSet.{0}} (g : Y ⟶ Z) [Mono g] (hg : ¬ trivialFibrations g) :
    AmbiRec g := by
  have := relE_isIso_of_mono g
  exact .next g hg (.base _ (MorphismProperty.rlp_of_isIso _ _))

/-- A Kan complex `X` has `toUnit X` in `J.rlp`. -/
theorem rlp_toUnit_of_kan {X : SSet.{0}} (hX : KanComplex X) :
    modelCategoryQuillen.J.rlp (toUnit X) := by
  have h1 : modelCategoryQuillen.J.rlp (terminal.from X) :=
    (modelCategoryQuillen.fibration_iff _).1 hX
  have h2 : modelCategoryQuillen.J.rlp (terminal.from X ≫ (terminalIsoIsTerminal
      isTerminalTensorUnit).hom) :=
    MorphismProperty.comp_mem _ _ _ h1 (MorphismProperty.rlp_of_isIso _ _)
  rwa [toUnit_unique (terminal.from X ≫ _) (toUnit X)] at h2

/-- Helper (the Tate canonical map over the zero ∞-category, any finite group): every edge is a
canonical map once `BG` is Kan and its path fibration reaches a trivial fibration by relative
path fibrations. -/
theorem zIsTateCanMap' {G : Type} [Group G] [Finite G] {C : QCat.{0}}
    (hC : Subterminal C.obj) (pt : Δ[0] ⟶ C.obj) (hK : KanComplex (nerve (SingleObj G)))
    (hA : AmbiRec (pathFibration (nerve (SingleObj G))))
    (H : LocalSystemHomology (nerve (SingleObj G)) C)
    (can : ((ihom (localSystems (nerve (SingleObj G)) C).obj).obj C.obj) _⦋1⦌) :
    IsTateCanonicalMap H can := by
  have hCt := isTerminalOfSubterminal hC pt
  have hpt (Y : SSet.{0}) : IsTerminal (localSystems Y C).obj := isTerminalLocalSystems Y hCt
  have hN : H.homology = H.cohomology := hom_eq_of_isTerminal hCt _ _
  have : IsIso (terminal.from (𝟙_ SSet.{0})) :=
    isIso_of_isTerminal' isTerminalTensorUnit terminalIsTerminal _
  have hF : Subterminal ((ihom (localSystems (nerve (SingleObj G)) C).obj).obj C.obj) :=
    sub_ihom hC
  let pF : Δ[0] ⟶ (ihom (localSystems (nerve (SingleObj G)) C).obj).obj C.obj := ptIhom pt
  refine ⟨inferInstance, isStableCategory_of_subterminal hC pt,
    zPushforward C hCt _, eqToIso (hom_eq_of_isTerminal (hpt _) _ _),
    eqToHom (hom_eq_of_isTerminal (hpt _) _ _), zPushforward C hCt _,
    eqToIso (hom_eq_of_isTerminal (hpt _) _ _), eqToHom hN, fst _ Δ[1] ≫ H.homology.hom,
    ambi_zero hC pt hA _ _,
    (congrArg (IsHomotopyClassOf _) ((hpt _).hom_ext _ _)).mpr (isHomotopyClassOf_eqToHom _),
    ⟨inferInstance, rlp_toUnit_of_kan hK,
      isLocalSystemPullback_constLocalSystem _ _, ⟨isLimitPullbackConeFstSnd _⟩,
      @Subsingleton.elim _ (subsingleton_twoCell_of_isTerminal (hpt _) _ _) _ _⟩,
    @Subsingleton.elim _ (subsingleton_twoCell_of_isTerminal (hpt _) _ _) _ _,
    isHomotopyClassOf_eqToHom hN, by rw [lift_fst_assoc]; exact Category.id_comp _,
    by rw [lift_fst_assoc, Category.id_comp, hN], simplex_eq' hF _ _, SSet.yonedaEquiv pF,
    Edge.mk (ptSimplex pF 1) (simplex_eq' hF _ _) (simplex_eq' hF _ _),
    Edge.mk (ptSimplex pF 1) (simplex_eq' hF _ _) (simplex_eq' hF _ _),
    Edge.mk (ptSimplex pF 1) (simplex_eq' hF _ _) (simplex_eq' hF _ _),
    Edge.CompStruct.mk (ptSimplex pF 2) (simplex_eq' hF _ _) (simplex_eq' hF _ _)
      (simplex_eq' hF _ _),
    Edge.CompStruct.mk (ptSimplex pF 2) (simplex_eq' hF _ _) (simplex_eq' hF _ _)
      (simplex_eq' hF _ _),
    isZeroVertex_of_subterminal hF pF _, isPushoutSquare_of_subterminal hF pF _ _⟩

/-- `BC₂`, the classifying space of the rotation group of `Fin 2`. -/
abbrev nerveC₂ : SSet.{0} := nerve (SingleObj (FinPointed.cyclicGroup.{0} 2))

/-- Reduction (towards the degenerate `NormFrobenius` at `p = 2`): over the zero ∞-category,
every edge is a `C₂`-Tate canonical map as soon as the path fibration `e` of `BC₂` and its
relative path fibration `e'` are not trivial fibrations and `e'` is a monomorphism (then `e''`
is an isomorphism, `relE_isIso_of_mono`). `BC₂` is Kan by `kanComplex_nerve_singleObj`. -/
theorem isTateCanMap_two_of (h₁ : ¬ trivialFibrations (pathFibration nerveC₂))
    (h₂ : ¬ trivialFibrations (relE (pathFibration nerveC₂)))
    [Mono (relE (pathFibration nerveC₂))]
    (H : LocalSystemHomology nerveC₂ (underlyingQCat (𝟙 finPointedNerve.{0})))
    (can : ((ihom (localSystems nerveC₂ (underlyingQCat (𝟙 finPointedNerve.{0}))).obj).obj
      (underlyingCategory (𝟙 finPointedNerve.{0}))) _⦋1⦌) :
    IsTateCanonicalMap H can :=
  zIsTateCanMap' subterminal_underlying_id underlyingPoint (kanComplex_nerve_singleObj _)
    (.next _ h₁ (ambiRec_of_mono _ h₂)) H can

end Zero

noncomputable section PathBG

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  SSet

variable {G : Type} [Group G]

/-- Maps into `BG` agree once they agree on edges. -/
theorem hom_ext_nerve {K : SSet.{0}} {φ ψ : K ⟶ nerve (SingleObj G)}
    (h : ∀ k : K _⦋1⦌, φ.app _ k = ψ.app _ k) : φ = ψ := by
  ext ⟨m⟩ x
  induction m using SimplexCategory.rec with | _ n => ?_
  refine ext_pot fun k => ?_
  have e (ρ : K ⟶ nerve (SingleObj G)) : pot (ρ.app _ x) k =
      pot (ρ.app _ (K.map (SimplexCategory.mkOfLe 0 k (Fin.zero_le k)).op x)) 1 := by
    rw [NatTrans.naturality_apply]
    rfl
  exact (e φ).trans ((congrArg (pot · 1) (h _)).trans (e ψ).symm)

/-- An edge of `BG` is determined by its label. -/
theorem edge_ext {x y : (nerve (SingleObj G)) _⦋1⦌} (h : rel x 0 1 = rel y 0 1) : x = y := by
  have h' : pot x 1 = pot y 1 := by
    have := h
    simp only [rel] at this
    rwa [pot_zero x, pot_zero y, inv_one, mul_one, mul_one] at this
  refine ext_pot fun k => ?_
  fin_cases k
  · exact (pot_zero x).trans (pot_zero y).symm
  · exact h'

/-- A degenerate edge of `BG` has label `1`. -/
theorem rel_σ_zero (v : (nerve (SingleObj G)) _⦋0⦌) :
    rel ((nerve (SingleObj G)).σ 0 v) 0 1 = 1 := by
  show pot _ 1 * (pot _ 0)⁻¹ = 1
  rw [pot_zero ((nerve (SingleObj G)).σ 0 v), inv_one, mul_one]
  exact v.map_id 0

/-- The long edge of a 2-simplex of `BG` is the composite of the short ones. -/
theorem rel_δ_one (y : (nerve (SingleObj G)) _⦋2⦌) :
    rel ((nerve (SingleObj G)).δ 1 y) 0 1 =
      rel ((nerve (SingleObj G)).δ 0 y) 0 1 * rel ((nerve (SingleObj G)).δ 2 y) 0 1 := by
  rw [rel_δ, rel_δ, rel_δ]
  show rel y 0 2 = rel y 1 2 * rel y 0 1
  simp only [rel]
  group

/-- The constant edge of `Δ¹` at a vertex is its degeneracy. -/
theorem const_app_one {X : SSet.{0}} (w : Δ[1] _⦋0⦌) (x : X _⦋1⦌) :
    (const w : X ⟶ Δ[1]).app _ x = Δ[1].σ 0 w := by
  show Δ[1].map _ w = Δ[1].map _ w
  rw [SimplexCategory.eq_const_to_zero (SimplexCategory.σ 0)]

/-- A square `Φ : Δ¹ ⊗ (Δ¹ ⊗ Z) ⟶ BG` (first factor `t`, second `s`) whose two
`t`-ends are constant in `s` is constant in `s` (its squares commute). -/
theorem const_in_s {Z : SSet.{0}} (Φ : Δ[1] ⊗ (Δ[1] ⊗ Z) ⟶ nerve (SingleObj G))
    (hc : ∀ w : Δ[1] _⦋0⦌, ∃ c : Z ⟶ nerve (SingleObj G),
      lift (const w) (𝟙 _) ≫ Φ = snd _ _ ≫ c) :
    (Δ[1] ◁ (snd _ _ ≫ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z))) ≫ Φ = Φ := by
  have nat (i : Fin 3) (a b : Δ[1] _⦋2⦌) (c : Z _⦋2⦌) :
      Φ.app _ (Δ[1].δ i a, (Δ[1].δ i b, Z.δ i c)) =
        (nerve (SingleObj G)).δ i (Φ.app _ (a, (b, c))) :=
    δ_naturality_apply Φ i (a, (b, c))
  have hdeg (w : Δ[1] _⦋0⦌) (s : Δ[1] _⦋1⦌) (z : Z _⦋0⦌) :
      rel (Φ.app _ (Δ[1].σ 0 w, (s, Z.σ 0 z))) 0 1 = 1 := by
    obtain ⟨c, hc⟩ := hc w
    have := congrArg (fun f => f.app (Opposite.op ⦋1⦌) (s, Z.σ 0 z)) hc
    change Φ.app _ ((const w : (Δ[1] ⊗ Z : SSet.{0}) ⟶ Δ[1]).app _ (s, Z.σ 0 z), (s, Z.σ 0 z)) =
      c.app _ (Z.σ 0 z) at this
    erw [const_app_one] at this
    rw [this, σ_naturality_apply, rel_σ_zero]
  have a1 {X : SSet.{0}} (x : X _⦋1⦌) : X.δ 1 (X.σ 1 x) = x := δ_comp_σ_self_apply 1 x
  have a2 {X : SSet.{0}} (x : X _⦋1⦌) : X.δ 1 (X.σ 0 x) = x := δ_comp_σ_succ_apply 0 x
  have a3 {X : SSet.{0}} (x : X _⦋1⦌) : X.δ 2 (X.σ 1 x) = x := δ_comp_σ_succ_apply 1 x
  have a4 {X : SSet.{0}} (x : X _⦋1⦌) : X.δ 0 (X.σ 0 x) = x := δ_comp_σ_self_apply 0 x
  have a5 {X : SSet.{0}} (x : X _⦋1⦌) : X.δ 0 (X.σ 1 x) = X.σ 0 (X.δ 0 x) :=
    δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl x
  have a6 {X : SSet.{0}} (x : X _⦋1⦌) : X.δ 2 (X.σ 0 x) = X.σ 0 (X.δ 1 x) :=
    δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) x
  apply hom_ext_nerve
  rintro ⟨t, s, z⟩
  change Φ.app _ (t, ((const (stdSimplex.obj₀Equiv.symm 0) : Z ⟶ Δ[1]).app _ z, z)) =
    Φ.app _ (t, (s, z))
  rw [const_app_one]
  let ι : Δ[1] _⦋1⦌ := stdSimplex.objMk₁ 1
  have h₁ := rel_δ_one (Φ.app _ (Δ[1].σ 1 t, (Δ[1].σ 0 ι, Z.σ 1 z)))
  rw [← nat, ← nat, ← nat, a1, a2, a1, a5, a4, a5, a3, a6, a3, hdeg, one_mul] at h₁
  have h₂ := rel_δ_one (Φ.app _ (Δ[1].σ 0 t, (Δ[1].σ 1 ι, Z.σ 0 z)))
  rw [← nat, ← nat, ← nat, a2, a1, a2, a4, a5, a4, a6, a3, a6, hdeg, mul_one] at h₂
  have e₀ : Δ[1].δ 1 ι = stdSimplex.obj₀Equiv.symm 0 := by decide
  have e₁ : Δ[1].δ 0 ι = stdSimplex.obj₀Equiv.symm 1 := by decide
  rw [e₀] at h₁
  rw [e₁] at h₂
  have hs : s = Δ[1].σ 0 (stdSimplex.obj₀Equiv.symm 1) ∨ s = ι ∨
      s = Δ[1].σ 0 (stdSimplex.obj₀Equiv.symm 0) := by
    obtain ⟨i, rfl⟩ := stdSimplex.objMk₁_surjective s
    fin_cases i <;> decide
  rcases hs with rfl | rfl | rfl
  · exact edge_ext (by rw [← h₂, h₁])
  · exact edge_ext h₁.symm
  · rfl

/-- `BG` has one vertex. -/
instance subsingleton_nerve_zero : Subsingleton ((nerve (SingleObj G)) _⦋0⦌) :=
  ⟨fun x y => ext_pot fun k => by
    fin_cases k; exact (pot_zero x).trans (pot_zero y).symm⟩

/-- Maps from the point into `BG × BG` agree. -/
theorem hom_ext_point₂ (a b : Δ[0] ⟶ nerve (SingleObj G) ⊗ nerve (SingleObj G)) : a = b :=
  CartesianMonoidalCategory.hom_ext _ _ (yonedaEquiv.injective (Subsingleton.elim _ _))
    (yonedaEquiv.injective (Subsingleton.elim _ _))

theorem pathFibration_fst (X : SSet.{0}) :
    pathFibration X ≫ fst X X = evalAt X (stdSimplex.obj₀Equiv.symm 0) := lift_fst _ _

theorem pathFibration_snd (X : SSet.{0}) :
    pathFibration X ≫ snd X X = evalAt X (stdSimplex.obj₀Equiv.symm 1) := lift_snd _ _

theorem lift_const_uncurry {K Y X : SSet.{0}} (A : Y ⟶ (ihom K).obj X) (k : K _⦋0⦌) :
    lift (const k) (𝟙 Y) ≫ uncurry A = A ≫ evalAt X k := by
  rw [← curry_comp_evalAt, curry_uncurry]

/-- A family of paths in `BG` over constant paths of `BG × BG` is constant (`BG` is
the nerve of a groupoid with one object: a commuting square with identity sides). -/
theorem path_const {Z : SSet.{0}} (A : Δ[1] ⊗ Z ⟶ (ihom Δ[1]).obj (nerve (SingleObj G)))
    (c : Z ⟶ nerve (SingleObj G) ⊗ nerve (SingleObj G))
    (h : A ≫ pathFibration _ = snd _ _ ≫ c) :
    A = snd _ _ ≫ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ≫ A := by
  have hc : ∀ w : Δ[1] _⦋0⦌, ∃ c' : Z ⟶ nerve (SingleObj G),
      lift (const w) (𝟙 _) ≫ uncurry A = snd _ _ ≫ c' := by
    intro w
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
    rw [lift_const_uncurry]
    fin_cases i
    · exact ⟨c ≫ fst _ _, by
        rw [← Category.assoc, ← h]
        exact (Category.assoc _ _ _).trans (congrArg (A ≫ ·) (pathFibration_fst _)).symm⟩
    · exact ⟨c ≫ snd _ _, by
        rw [← Category.assoc, ← h]
        exact (Category.assoc _ _ _).trans (congrArg (A ≫ ·) (pathFibration_snd _)).symm⟩
  have hk := const_in_s (uncurry A) hc
  calc A = curry (uncurry A) := (curry_uncurry A).symm
    _ = curry ((Δ[1] ◁ (snd _ _ ≫ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z))) ≫
        uncurry A) := by rw [hk]
    _ = _ := by rw [curry_natural_left, curry_uncurry, Category.assoc]

/-- The two ends of such a family agree. -/
theorem path_ends {Z : SSet.{0}} (A : Δ[1] ⊗ Z ⟶ (ihom Δ[1]).obj (nerve (SingleObj G)))
    (c : Z ⟶ nerve (SingleObj G) ⊗ nerve (SingleObj G))
    (h : A ≫ pathFibration _ = snd _ _ ≫ c) (w : Δ[1] _⦋0⦌) :
    lift (const w) (𝟙 Z) ≫ A = lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ≫ A := by
  conv_lhs => rw [path_const A c h]
  rw [lift_snd_assoc, Category.id_comp]

/-- A simplex `x` of the relative path space of `pathFibration BG`, as a family of
paths of `Fun(Δ¹, BG)` over constant paths of `BG × BG`. -/
theorem relP_pathFibration {T : SSet.{0}} (x : T ⟶ relP (pathFibration (nerve (SingleObj G)))) :
    uncurry (x ≫ pullback.fst _ _) ≫ pathFibration _ = snd _ _ ≫ x ≫ pullback.snd _ _ := by
  rw [← uncurry_natural_right, Category.assoc, pullback.condition, ← Category.assoc,
    uncurry_natural_left, uncurry_curry, whiskerLeft_snd]

theorem relE_fst {Y Z : SSet.{0}} (f : Y ⟶ Z) :
    relE f ≫ pullback.fst f f =
      pullback.fst _ _ ≫ evalAt Y (stdSimplex.obj₀Equiv.symm 0) := by
  rw [relE, pullback.lift_fst, pathFibration_fst]

theorem relE_snd {Y Z : SSet.{0}} (f : Y ⟶ Z) :
    relE f ≫ pullback.snd f f =
      pullback.fst _ _ ≫ evalAt Y (stdSimplex.obj₀Equiv.symm 1) := by
  rw [relE, pullback.lift_snd, pathFibration_snd]

/-- The relative path fibration of the path fibration of `BG` is a monomorphism. -/
instance mono_relE_pathFibration : Mono (relE (pathFibration (nerve (SingleObj G)))) := by
  constructor
  intro T x y hxy
  have hx := relP_pathFibration x
  have hy := relP_pathFibration y
  have h0 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (T : SSet.{0})) ≫
      uncurry (x ≫ pullback.fst _ _) =
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 T) ≫ uncurry (y ≫ pullback.fst _ _) := by
    rw [lift_const_uncurry, lift_const_uncurry, Category.assoc, Category.assoc, ← relE_fst,
      ← Category.assoc, hxy, Category.assoc]
  have hA : x ≫ pullback.fst _ _ = y ≫ pullback.fst _ _ := by
    apply uncurry_injective
    rw [path_const _ _ hx, path_const _ _ hy, h0]
  apply pullback.hom_ext hA
  rw [← relP_condition_aux _ (stdSimplex.obj₀Equiv.symm 0), ← Category.assoc, hA,
    Category.assoc]

/-- The path of `BG` of label `g`, as a vertex map into `Fun(Δ¹, BG)`. -/
def labelPath (g : G) : Δ[0] ⟶ (ihom Δ[1]).obj (nerve (SingleObj G)) :=
  curry (fst _ _ ≫ yonedaEquiv.symm (mkPot ![1, g]))

theorem labelPath_injective {g h : G} (e : labelPath g = labelPath h) : g = h := by
  have e' := congrArg (fun p => lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫ uncurry p) e
  simp only [labelPath, uncurry_curry, lift_fst_assoc, Category.id_comp] at e'
  have := congrArg (fun p => rel p 0 1) (yonedaEquiv.symm.injective e')
  simpa [rel_mkPot] using this

/-- The relative path fibration of the path fibration of `BG` is not a trivial fibration, for
`G` nontrivial (two paths with the same ends and different labels are not homotopic). -/
theorem not_trivialFibration_relE {g : G} (hg : g ≠ 1) :
    ¬ trivialFibrations (relE (pathFibration (nerve (SingleObj G)))) := by
  intro hf
  have := hf _ (MorphismProperty.monomorphisms.infer_property
    (relE (pathFibration (nerve (SingleObj G)))))
  have sq : CommSq (𝟙 _) (relE (pathFibration (nerve (SingleObj G))))
    (relE (pathFibration (nerve (SingleObj G)))) (𝟙 _) := ⟨by simp⟩
  let w : Δ[0] ⟶ pullback (pathFibration (nerve (SingleObj G)))
      (pathFibration (nerve (SingleObj G))) :=
    pullback.lift (labelPath g) (labelPath (1 : G)) (hom_ext_point₂ _ _)
  obtain ⟨x, hx⟩ : ∃ x, x ≫ relE _ = w := ⟨w ≫ sq.lift, by simp⟩
  have e := path_ends (uncurry (x ≫ pullback.fst _ _)) _ (relP_pathFibration x)
    (stdSimplex.obj₀Equiv.symm 1)
  rw [lift_const_uncurry, lift_const_uncurry, Category.assoc, Category.assoc, ← relE_fst,
    ← relE_snd] at e
  simp only [← Category.assoc, hx] at e
  simp only [w, pullback.lift_fst, pullback.lift_snd] at e
  exact hg (labelPath_injective e).symm

/-- The map `Δ[a] × Δ[b] ⟶ BG` with vertex potentials `φ`. -/
def potMap {a b : ℕ} (φ : Fin (a + 1) → Fin (b + 1) → G) :
    (Δ[a] ⊗ Δ[b] : SSet.{0}) ⟶ nerve (SingleObj G) where
  app m := ↾fun x => mkPot (n := m.unop.len) fun k =>
    φ ((stdSimplex.objEquiv x.1).toOrderHom k) ((stdSimplex.objEquiv x.2).toOrderHom k)
  naturality _ _ _ := rfl

/-- The square `Δ¹ × Δ¹ ⟶ BG` with potential `g` at `(1, 1)` and `1` elsewhere. -/
def cornerSquare (g : G) : Δ[1] ⟶ (ihom Δ[1]).obj (nerve (SingleObj G)) :=
  curry (potMap fun t s => if t = 1 ∧ s = 1 then g else 1)

theorem cornerSquare_ends {g : G} (e : stdSimplex.δ 0 ≫ cornerSquare g =
    stdSimplex.δ 1 ≫ cornerSquare g) : g = 1 := by
  have e' := congrArg uncurry e
  rw [cornerSquare, ← curry_natural_left, ← curry_natural_left, uncurry_curry,
    uncurry_curry] at e'
  have := congrArg (fun P => rel (P.app (Opposite.op ⦋1⦌)
    (stdSimplex.objMk₁ 1, stdSimplex.const 0 0 _)) 0 1) e'
  change rel (mkPot (n := 1) _) 0 1 = rel (mkPot (n := 1) _) 0 1 at this
  rw [rel_mkPot, rel_mkPot] at this
  beta_reduce at this
  split_ifs at this <;> simp_all (config := { decide := true })

/-- The path fibration of `BG` is not a trivial fibration, for `G` nontrivial (`∂Δ¹ ⊆ Δ¹`
does not lift: two paths with the same ends and different labels are not homotopic). -/
theorem not_trivialFibration_pathFibration {g : G} (hg : g ≠ 1) :
    ¬ trivialFibrations (pathFibration (nerve (SingleObj G))) := by
  intro hf
  have := hf _ (MorphismProperty.monomorphisms.infer_property (boundary.{0} 1).ι)
  obtain ⟨q₀⟩ : Nonempty (Δ[0] ⟶ nerve (SingleObj G) ⊗ nerve (SingleObj G)) :=
    ⟨stdSimplex.δ 0 ≫ cornerSquare g ≫ pathFibration _⟩
  have sq : CommSq ((boundary.{0} 1).ι ≫ cornerSquare g) (boundary.{0} 1).ι
      (pathFibration _) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ q₀) :=
    ⟨boundary.hom_ext fun _ => hom_ext_point₂ _ _⟩
  have ht : fst (Δ[1] : SSet.{0}) Δ[0] ≫ stdSimplex.isTerminalObj₀.from Δ[1] =
      snd (Δ[1] : SSet.{0}) Δ[0] ≫ stdSimplex.isTerminalObj₀.from Δ[0] :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have e := path_ends (fst (Δ[1] : SSet.{0}) Δ[0] ≫ sq.lift)
    (stdSimplex.isTerminalObj₀.from Δ[0] ≫ q₀)
    (by rw [Category.assoc, sq.fac_right, ← Category.assoc, ht, Category.assoc])
    (stdSimplex.obj₀Equiv.symm 1)
  simp only [lift_fst_assoc] at e
  rw [← stdSimplex.δ_zero_eq_const, ← stdSimplex.δ_one_eq_const, ← boundary.ι_ι,
    ← boundary.ι_ι, Category.assoc, Category.assoc, sq.fac_left, ← Category.assoc,
    ← Category.assoc, boundary.ι_ι, boundary.ι_ι] at e
  exact hg (cornerSquare_ends e)

/-- The rotation generating `C₂`. -/
def rotC₂ : FinPointed.cyclicGroup.{0} 2 := ⟨⟨finRotate 2, Subgroup.mem_zpowers _⟩⟩

theorem rotC₂_ne_one : rotC₂ ≠ 1 := fun h =>
  absurd (congrArg (fun x : FinPointed.cyclicGroup.{0} 2 => (x.down : Equiv.Perm (Fin 2)) 0) h)
    (by decide)

/-- Over the zero ∞-category every edge is a `C₂`-Tate canonical map (`isTateCanMap_two_of`,
its three hypotheses proved). -/
theorem isTateCanMap_two
    (H : LocalSystemHomology nerveC₂ (underlyingQCat (𝟙 finPointedNerve.{0})))
    (can : ((ihom (localSystems nerveC₂ (underlyingQCat (𝟙 finPointedNerve.{0}))).obj).obj
      (underlyingCategory (𝟙 finPointedNerve.{0}))) _⦋1⦌) :
    IsTateCanonicalMap H can :=
  isTateCanMap_two_of (not_trivialFibration_pathFibration rotC₂_ne_one)
    (not_trivialFibration_relE rotC₂_ne_one) H can

end PathBG

noncomputable section ZeroModel

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  SSet

/-- `⟨0⟩` is initial in `Fin∗`. -/
theorem fromZero_ext {X : FinPointed} (f g : FinPointed.of 0 ⟶ X) : f = g :=
  InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by
    cases x with
    | none => exact f.hom.map_point.trans g.hom.map_point.symm
    | some i => exact i.elim0))

section Chain

variable {G : Type} [Group G] {n : ℕ} (ρ : G →* Equiv.Perm (Fin n))

/-- `⟨0⟩ ⟶ ⟨n⟩`, natural for the permutation action. -/
def zeroToPerm : (Functor.const (SingleObj G)).obj (FinPointed.of 0) ⟶
    FinPointed.permFunctor ρ where
  app _ := FinPointed.ofPartial Fin.elim0
  naturality _ _ _ := fromZero_ext _ _

/-- The fold `⟨n⟩ ⟶ ⟨1⟩`, invariant under the permutation action. -/
def permToOne : FinPointed.permFunctor ρ ⟶
    (Functor.const (SingleObj G)).obj (FinPointed.of 1) where
  app _ := FinPointed.fold n
  naturality _ _ _ := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by
    cases x <;> rfl))

/-- The chain `⟨0⟩ ⟶ ⟨n⟩ ⟶ ⟨1⟩` of `G`-diagrams, as a functor on `[2] × BG`. -/
def sgFunctor : Fin 3 × SingleObj G ⥤ FinPointed :=
  Functor.uncurry.obj (ComposableArrows.mk₂ (zeroToPerm ρ) (permToOne ρ))

end Chain

/-- The map `BG × Δ[m] ⟶ N(Fin∗)` of a functor `[m] × BG ⥤ Fin∗`. -/
def prodMap {G : Type} [Group G] {m : ℕ} (F : Fin (m + 1) × SingleObj G ⥤ FinPointed) :
    nerve (SingleObj G) ⊗ Δ[m] ⟶ finPointedNerve.{0} where
  app _ := ↾fun x => ULift.up
    ((stdSimplex.objEquiv x.2).toOrderHom.monotone.functor.prod' x.1 ⋙ F)
  naturality _ _ _ := rfl

/-- `C₂` rotating `⟨2⟩`. -/
abbrev ρ₂ := FinPointed.cyclicRotation.{0} 2

/-- The family `Sg` of 2-simplices `⟨0⟩ ⟶ ⟨2⟩ ⟶ ⟨1⟩` over `BC₂`. -/
def zSg : nerveC₂ ⊗ Δ[2] ⟶ finPointedNerve.{0} := prodMap (sgFunctor ρ₂)

/-- The zero ∞-category. -/
abbrev Cz : SSet.{0} := underlyingCategory (𝟙 finPointedNerve.{0})

/-- Its object. -/
def onePt : Cz _⦋0⦌ := SSet.yonedaEquiv underlyingPoint

/-- The unit edge `⟨0⟩ ⟶ ⟨1⟩`. -/
abbrev zE : finPointedNerve.{0} _⦋1⦌ :=
  finStarEdge (FinPointed.ofPartial (m := 0) (n := 1) Fin.elim0)

theorem zSg_v0 : lift (𝟙 nerveC₂) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ zSg =
    const (faceOf 1 zE) := by
  ext m x
  apply ULift.ext
  exact CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => fromZero_ext _ _)

theorem zSg_v1 : lift (𝟙 nerveC₂) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ zSg =
    permNerveMap ρ₂ := by
  ext m x
  apply ULift.ext
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => ?_)
  exact InducedCategory.hom_ext (Pointed.Hom.ext (funext fun y => by cases y <;> rfl))

theorem zSg_v2 : lift (𝟙 nerveC₂) (const (stdSimplex.obj₀Equiv.symm 2)) ≫ zSg =
    const (finStarVertex 1) := by
  ext m x
  apply ULift.ext
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => ?_)
  exact InducedCategory.hom_ext (Pointed.Hom.ext (funext fun y => by cases y <;> rfl))

theorem prodMap_whisker {G : Type} [Group G] {m k : ℕ} (θ : ⦋k⦌ ⟶ ⦋m⦌)
    (F : Fin (m + 1) × SingleObj G ⥤ FinPointed) :
    (nerve (SingleObj G) ◁ SSet.stdSimplex.map θ) ≫ prodMap F =
      prodMap ((θ.toOrderHom.monotone.functor.prod (𝟭 _)) ⋙ F) := rfl

theorem snd_yoneda {G : Type} [Group G] {m : ℕ} (y : finPointedNerve.{0} _⦋m⦌) :
    snd (nerve (SingleObj G)) Δ[m] ≫ SSet.yonedaEquiv.symm y =
      prodMap (CategoryTheory.Prod.fst _ _ ⋙ y.down) :=
  rfl

theorem zSg_δ₁ : (nerveC₂ ◁ stdSimplex.δ 1) ≫ zSg = snd _ _ ≫ SSet.yonedaEquiv.symm zE := by
  rw [snd_yoneda]
  refine (prodMap_whisker (SimplexCategory.δ 1) _).trans (congrArg prodMap ?_)
  refine CategoryTheory.Functor.ext (fun ⟨a, _⟩ => by fin_cases a <;> rfl)
    (fun ⟨a, _⟩ ⟨b, _⟩ ⟨f, _⟩ => ?_)
  fin_cases a <;> fin_cases b
  · exact fromZero_ext _ _
  · exact fromZero_ext _ _
  · exact absurd (leOfHom f : (1 : Fin 2) ≤ 0) (by decide)
  · exact InducedCategory.hom_ext (Pointed.Hom.ext (funext fun y => by cases y <;> rfl))

theorem zLift {v : Δ[1] _⦋0⦌} {w : Δ[2] _⦋0⦌} (hw : (stdSimplex.δ 0).app _ v = w) :
    lift (𝟙 (nerveC₂ ⊗ Cz)) (const v) ≫ (fst _ _ ▷ Δ[1]) ≫ (nerveC₂ ◁ stdSimplex.δ 0) =
      fst _ _ ≫ lift (𝟙 _) (const w) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [hw]

/-- `X ↦ X ⊗ X` over the zero ∞-category, `C₂` swapping the factors of `⟨2⟩`. -/
def zPower : EquivariantTensorProduct (𝟙 finPointedNerve.{0}) ρ₂ (fun _ => 𝟙 Cz) where
  tuple := fst _ _ ≫ permNerveMap ρ₂
  tensor := snd _ _
  invariant _ _ := rfl
  tuple_proj := Category.comp_id _
  tuple_equiv _ _ := isCocartesianEdge_id _
  componentTransport i := snd _ _ ≫ SSet.yonedaEquiv.symm (finStarEdge (FinPointed.proj 2 i))
  componentTransport_spec i := by
    have e₀ : lift (const (nerveEquiv.symm (SingleObj.star _))) (𝟙 Cz) ≫ fst _ _ ≫
        permNerveMap ρ₂ = const (finStarVertex 2) := by
      rw [lift_fst_assoc]
      erw [const_comp]
      exact congrArg const (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
    rw [e₀, underlyingι_id]
    exact isCocartesianTransport_id (FinPointed.proj 2 i)
  foldTransport := (fst _ _ ▷ Δ[1]) ≫ (nerveC₂ ◁ stdSimplex.δ 0) ≫ zSg
  foldTransport_spec := by
    refine ⟨?_, ?_, fun b => ⟨?_, isCocartesianEdge_id _⟩⟩
    · rw [← Category.assoc, ← Category.assoc, Category.assoc _ _ (nerveC₂ ◁ _),
        zLift (w := stdSimplex.obj₀Equiv.symm 1) (by decide), Category.assoc, zSg_v1]
    · rw [← Category.assoc, ← Category.assoc, Category.assoc _ _ (nerveC₂ ◁ _),
        zLift (w := stdSimplex.obj₀Equiv.symm 2) (by decide), Category.assoc, zSg_v2,
        underlyingι_id]
      rfl
    · apply ULift.ext
      exact ComposableArrows.ext₁ rfl rfl
        (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun y => by cases y <;> rfl)))

/-- `C_*(BC₂; -)` and `C^*(BC₂; -)` over the zero ∞-category. -/
def zHom : LocalSystemHomology nerveC₂ (underlyingQCat (𝟙 finPointedNerve.{0})) :=
  zHomology nerveC₂ _ isTerminalUnderlyingId

/-- The canonical map `(-)^{hC₂} ⟶ (-)^{tC₂}` over the zero ∞-category. -/
def zCan : ((ihom (localSystems nerveC₂ (underlyingQCat (𝟙 finPointedNerve.{0}))).obj).obj
    Cz) _⦋1⦌ :=
  ptSimplex (ptIhom underlyingPoint) 1

/-- Degenerate: the `2`-fold Tate construction of the zero stably symmetric monoidal
∞-category `𝟙 : N(Fin∗) ⟶ N(Fin∗)` (`C = 0`, `p = 2`). -/
def zTate : PFoldTateConstruction (𝟙 finPointedNerve.{0}) 2 zHom where
  prime := Nat.prime_two
  stablySymmetricMonoidal := isStablySymmetricMonoidal_id
  power := zPower
  can := zCan
  isCan := isTateCanMap_two zHom zCan

/-- The (unique) edge of `Fun(C, C)`. -/
def zΔp : ((ihom Cz).obj Cz) _⦋1⦌ := ptSimplex (ptIhom underlyingPoint) 1

theorem isEquivalenceEdge_of_subterminal {X : SSet.{0}} (hX : Subterminal X) (p : Δ[0] ⟶ X)
    (s : X _⦋1⦌) : IsEquivalenceEdge s := by
  have := subsingleton_hom_hoFunctor_of_isTerminal (isTerminalOfSubterminal hX p)
  exact ⟨⟨eqToHom (congrArg _ (simplex_eq' hX _ _)), @Subsingleton.elim _ (this _ _) _ _,
    @Subsingleton.elim _ (this _ _) _ _⟩⟩

theorem underlyingι_onePt : (underlyingι (𝟙 finPointedNerve.{0})).app _ onePt =
    finStarVertex 1 := by
  rw [onePt, ← SSet.yonedaEquiv_comp, underlyingι_id]
  show finPointedNerve.{0}.map _ _ = _
  rw [← SimplexCategory.eq_const_to_zero (𝟙 _), op_id, Functor.map_id_apply]

/-- The 2-simplex `⟨0⟩ ⟶ ⟨1⟩ = ⟨1⟩` of `N(Fin∗)`. -/
def zT2 : finPointedNerve.{0} _⦋2⦌ := finPointedNerve.σ 1 zE

theorem zTate_diagonal : IsTateDiagonal zTate zΔp := by
  have hF : Subterminal ((ihom Cz).obj Cz) := sub_ihom subterminal_underlying_id
  have hB : Subterminal ((ihom nerveC₂).obj Cz) := sub_ihom subterminal_underlying_id
  have hδ (i : Fin 3) : (nerveC₂ ◁ stdSimplex.δ i) ≫ snd _ _ ≫ SSet.yonedaEquiv.symm zT2 =
      snd _ _ ≫ SSet.yonedaEquiv.symm (finPointedNerve.δ i zT2) := by
    rw [← Category.assoc, whiskerLeft_snd, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
  have h2 : finPointedNerve.δ 2 zT2 = zE := δ_comp_σ_succ_apply 1 zE
  have h1 : finPointedNerve.δ 1 zT2 = zE := δ_comp_σ_self_apply 1 zE
  have h0 : finPointedNerve.δ 0 zT2 = finPointedNerve.σ 0 (finStarVertex 1) := by
    exact (δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl zE).trans
      (congrArg _ (ULift.ext _ _ (ComposableArrows.ext₀ rfl)))
  refine ⟨simplex_eq' hF _ _, simplex_eq' hF _ _, onePt, zE,
    fst _ _, zSg,
    snd _ _ ≫ SSet.yonedaEquiv.symm zT2, isTerminalUnderlyingId.from _,
    ptSimplex underlyingPoint 2, ptSimplex underlyingPoint 2,
    fun i => ULift.up (ComposableArrows.mk₂ (FinPointed.ofPartial (m := 0) (n := 2) Fin.elim0)
      (FinPointed.proj 2 i)),
    ⟨rfl, isCocartesianEdge_id _, ?_⟩,
    (congrArg (IsHomotopyClassOf _) (isTerminalUnderlyingId.hom_ext _ _)).mpr
      (isHomotopyClassOf_eqToHom (hom_eq_of_isTerminal isTerminalUnderlyingId _ _)),
    subterminal_underlying_id _ _, subterminal_underlying_id _ _, zSg_v0, ?_, ?_,
    fun _ => isCocartesianEdge_id _, ?_, fun i => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_,
    isEquivalenceEdge_of_subterminal hB (ptIhom underlyingPoint) _,
    simplex_eq' hB _ _, simplex_eq' hB _ _, simplex_eq' subterminal_underlying_id _ _,
    simplex_eq' subterminal_underlying_id _ _, simplex_eq' subterminal_underlying_id _ _,
    simplex_eq' subterminal_underlying_id _ _, simplex_eq' subterminal_underlying_id _ _⟩
  · rw [underlyingι_onePt]
    exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  · rw [zSg_v1]
    exact ((lift_fst_assoc _ _ _).trans (Category.id_comp _)).symm
  · rw [zSg_v2, ← Category.assoc, underlyingι_id]
  · show _ = (lift (𝟙 nerveC₂) (const onePt) ▷ Δ[1]) ≫ (fst _ _ ▷ Δ[1]) ≫ _
    rw [← Category.assoc, ← comp_whiskerRight, lift_fst, id_whiskerRight, Category.id_comp]
  · exact ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (fromZero_ext _ _))
  · show _ = SSet.yonedaEquiv (lift (const onePt) (𝟙 Δ[1]) ≫ snd _ _ ≫ _)
    rw [lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
    exact ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl
      (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun y => by cases y <;> rfl))))
  · exact ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (fromZero_ext _ _))
  · rw [hδ, h2]
  · rw [hδ, h1, zSg_δ₁]
  · rw [hδ, h0, underlyingι_id]
    have hc : SSet.yonedaEquiv.symm (finPointedNerve.{0}.σ 0 (finStarVertex 1)) =
        const (finStarVertex 1) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      show finPointedNerve.{0}.map _ _ = finPointedNerve.{0}.map _ _
      rw [SimplexCategory.eq_const_to_zero (SimplexCategory.σ 0)]
    rw [hc, comp_const]

/-- Degenerate witness: `Lurie's norm construction` over the zero stably symmetric monoidal
∞-category at `p = 2` (`R = 0`, `C₂` acting trivially on the zero object). -/
def zNormFrobenius : NormFrobenius zTate zΔp onePt where
  isTateDiagonal := zTate_diagonal
  action := ptSimplex (ptIhom underlyingPoint) 0
  action_base := simplex_eq' subterminal_underlying_id _ _
  norm := ptSimplex (ptIhom underlyingPoint) 1
  norm_src := simplex_eq' (sub_ihom subterminal_underlying_id) _ _
  norm_tgt := simplex_eq' (sub_ihom subterminal_underlying_id) _ _
  composite := ptSimplex underlyingPoint 2
  composite_diagonal := simplex_eq' subterminal_underlying_id _ _
  composite_norm := simplex_eq' subterminal_underlying_id _ _

end ZeroModel

end HT.Witnesses.AlgebraicTopology.Spectrum.PowerOperation.Tate
