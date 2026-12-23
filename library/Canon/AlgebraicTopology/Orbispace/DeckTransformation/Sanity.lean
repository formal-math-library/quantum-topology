import Canon.AlgebraicTopology.Orbispace.DeckTransformation
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Mathlib.CategoryTheory.Action
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.ZMod.Defs

section DeckSanity

universe u

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace SSet

/-- `Δ[0]` has exactly one simplex in each degree. -/
instance stdSimplex_zero_subsingleton (n : ℕ) : Subsingleton ((Δ[0] : SSet.{u}) _⦋n⦌) :=
  ⟨fun x y => stdSimplex.ext x y fun _ => Subsingleton.elim (α := Fin 1) _ _⟩

/-- `Δ[0]` is connected. -/
theorem isConnected_stdSimplex_zero : (Δ[0] : SSet.{u}).IsConnected := by
  rw [isConnected_iff]
  refine ⟨⟨fun a b => ?_⟩, ⟨stdSimplex.obj₀Equiv.symm 0⟩⟩
  obtain ⟨x, rfl⟩ := π₀.mk_surjective a
  obtain ⟨y, rfl⟩ := π₀.mk_surjective b
  rw [Subsingleton.elim x y]

/-- The group `ℤ/2`, written multiplicatively. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- Right multiplication by `h` on the action groupoid of `H` acting on itself. -/
def rightMul {H : Type} [Group H] (h : H) : ActionCategory H H ⥤ ActionCategory H H where
  obj x := ((x.back * h : H) : ActionCategory H H)
  map {x y} φ := ⟨φ.val, by
    show (φ.val : H) * (x.back * h) = y.back * h
    rw [← mul_assoc]
    exact congrArg (· * h) φ.2⟩

/-- Morphisms of an action groupoid are determined by their labels, through `eqToHom`s. -/
theorem actionCategory_eqToHom_comp_val {H X : Type} [Group H] [MulAction H X]
    {p p' q q' : ActionCategory H X} (h₁ : p = p') (h₂ : q' = q) (v : p' ⟶ q') :
    (eqToHom h₁ ≫ v ≫ eqToHom h₂).val = v.val := by
  subst h₁ h₂
  simp

/-- Right multiplication by an involution `h` is an involution of the action groupoid. -/
theorem rightMul_comp_self {H : Type} [Group H] (h : H) (hh : h * h = 1) :
    rightMul h ⋙ rightMul h = 𝟭 (ActionCategory H H) :=
  CategoryTheory.Functor.ext (fun x => by
    obtain ⟨⟨⟩, b⟩ := x
    exact congrArg (fun t : H => (⟨(), t⟩ : ActionCategory H H))
      ((fun t : H => show t * h * h = t by rw [mul_assoc, hh, mul_one]) b))
    (h_map := fun _ _ φ => Subtype.ext (by rw [actionCategory_eqToHom_comp_val]; rfl))

/-- The generator of `ℤ/2` is an involution. -/
theorem z2_gen_mul_self :
    (Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 : Z2) = 1 := by
  rw [← ofAdd_add, show (1 + 1 : ZMod 2) = 0 from rfl, ofAdd_zero]

/-- The nontrivial deck transformation of the universal cover `N(ℤ/2 ⋉ ℤ/2) ⟶ B(ℤ/2)`. -/
def deckSwap : DeckGroup (nerveMap (ActionCategory.π Z2 Z2)) :=
  Over.isoMk
    { hom := nerveMap (rightMul (Multiplicative.ofAdd 1))
      inv := nerveMap (rightMul (Multiplicative.ofAdd 1))
      hom_inv_id := by
        ext n x
        exact congrArg (fun F => x ⋙ F) (rightMul_comp_self _ z2_gen_mul_self)
      inv_hom_id := by
        ext n x
        exact congrArg (fun F => x ⋙ F) (rightMul_comp_self _ z2_gen_mul_self) }
    (by ext n x; rfl)

/-- `eqToHom` in an action groupoid is labelled by `1`. -/
theorem actionCategory_eqToHom_val {H X : Type} [Group H] [MulAction H X]
    {a b : ActionCategory H X} (h : a = b) : (eqToHom h).val = 1 := by
  subst h; rfl

/-- Chains of `H ⋉ X` with the same image in `BH` carry the same labels. -/
theorem actionCategory_val_eq_of_comp_π {H X : Type} [Group H] [MulAction H X] {n : ℕ}
    {y z : ComposableArrows (ActionCategory H X) n}
    (h : y ⋙ ActionCategory.π H X = z ⋙ ActionCategory.π H X) {j j' : Fin (n + 1)}
    (m : j ⟶ j') : (y.map m).val = (z.map m).val := by
  have hm := Functor.congr_hom h m
  simp only [Functor.comp_map, ActionCategory.π_map, eqToHom_refl, Category.id_comp,
    Category.comp_id] at hm
  exact hm

/-- Chains of `H ⋉ X` with the same image in `BH` agreeing at one object agree at every object. -/
theorem actionCategory_obj_eq_of_comp_π {H X : Type} [Group H] [MulAction H X] {n : ℕ}
    {y z : ComposableArrows (ActionCategory H X) n}
    (h : y ⋙ ActionCategory.π H X = z ⋙ ActionCategory.π H X) (k : Fin (n + 1))
    (hk : y.obj k = z.obj k) (j : Fin (n + 1)) : y.obj j = z.obj j := by
  apply (ActionCategory.objEquiv H X).symm.injective
  show (y.obj j).back = (z.obj j).back
  rcases le_total k j with hkj | hjk
  · have hy : (y.map (homOfLE hkj)).val • (y.obj k).back = (y.obj j).back :=
      (y.map (homOfLE hkj)).prop
    have hz : (z.map (homOfLE hkj)).val • (z.obj k).back = (z.obj j).back :=
      (z.map (homOfLE hkj)).prop
    rw [← hy, ← hz, actionCategory_val_eq_of_comp_π h, hk]
  · have hy : (y.map (homOfLE hjk)).val • (y.obj j).back = (y.obj k).back :=
      (y.map (homOfLE hjk)).prop
    have hz : (z.map (homOfLE hjk)).val • (z.obj j).back = (z.obj k).back :=
      (z.map (homOfLE hjk)).prop
    rw [← inv_smul_smul (y.map (homOfLE hjk)).val (y.obj j).back, hy,
      actionCategory_val_eq_of_comp_π h, hk, ← hz, inv_smul_smul]

/-- Chains of `H ⋉ X` with the same image in `BH` agreeing at one object are equal. -/
theorem actionCategory_eq_of_comp_π {H X : Type} [Group H] [MulAction H X] {n : ℕ}
    {y z : ComposableArrows (ActionCategory H X) n}
    (h : y ⋙ ActionCategory.π H X = z ⋙ ActionCategory.π H X) (k : Fin (n + 1))
    (hk : y.obj k = z.obj k) : y = z :=
  CategoryTheory.Functor.ext (actionCategory_obj_eq_of_comp_π h k hk) (fun _ _ m => by
    apply Subtype.ext
    rw [ActionCategory.comp_val, ActionCategory.comp_val, actionCategory_eqToHom_val,
      actionCategory_eqToHom_val, one_mul, mul_one]
    exact actionCategory_val_eq_of_comp_π h m)

/-- The group element labelling `0 ⟶ j` in a chain of `BH`. -/
def chainElt {H : Type} [Group H] {n : ℕ} (b : ComposableArrows (SingleObj H) n)
    (j : Fin (n + 1)) : H :=
  b.map (homOfLE (Fin.zero_le j))

theorem chainElt_map {H : Type} [Group H] {n : ℕ} (b : ComposableArrows (SingleObj H) n)
    {j j' : Fin (n + 1)} (m : j ⟶ j') : chainElt b j' = (b.map m : H) * chainElt b j := by
  unfold chainElt
  rw [← SingleObj.comp_as_mul, ← b.map_comp]
  exact congrArg b.map (Subsingleton.elim _ _)

/-- The lift of a chain `b` of `BH` to `N(H ⋉ X)` with `k`-th vertex `x`. -/
def liftChain {H X : Type} [Group H] [MulAction H X] {n : ℕ}
    (b : ComposableArrows (SingleObj H) n) (k : Fin (n + 1)) (x : X) :
    ComposableArrows (ActionCategory H X) n where
  obj j := ActionCategory.objEquiv H X ((chainElt b j * (chainElt b k)⁻¹) • x)
  map {j j'} m := ⟨b.map m, by
    show (b.map m : H) • ((chainElt b j * (chainElt b k)⁻¹) • x) =
      (chainElt b j' * (chainElt b k)⁻¹) • x
    rw [smul_smul, ← mul_assoc, ← chainElt_map]⟩
  map_id j := Subtype.ext (b.map_id j)
  map_comp m m' := Subtype.ext (b.map_comp m m')

theorem liftChain_comp_π {H X : Type} [Group H] [MulAction H X] {n : ℕ}
    (b : ComposableArrows (SingleObj H) n) (k : Fin (n + 1)) (x : X) :
    liftChain b k x ⋙ ActionCategory.π H X = b :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)

theorem liftChain_obj_self {H X : Type} [Group H] [MulAction H X] {n : ℕ}
    (b : ComposableArrows (SingleObj H) n) (k : Fin (n + 1)) (x : ActionCategory H X) :
    (liftChain b k ((ActionCategory.objEquiv H X).symm x)).obj k = x := by
  show ActionCategory.objEquiv H X ((chainElt b k * (chainElt b k)⁻¹) • _) = _
  rw [mul_inv_cancel, one_smul, Equiv.apply_symm_apply]

/-- The vertex `1` of `N(ℤ/2 ⋉ ℤ/2)`. -/
abbrev vertexOne : (nerve (ActionCategory Z2 Z2)) _⦋0⦌ :=
  ComposableArrows.mk₀ ((1 : Z2) : ActionCategory Z2 Z2)

/-- The identity of any simplicial set is a covering. -/
theorem isCovering_id (B : SSet.{u}) : IsCovering (𝟙 B) :=
  fun _ _ b _ he => ⟨b, ⟨rfl, he.symm⟩, fun _ hx => hx.1⟩

/-- `Δ[1] ⟶ Δ[0]` is not a covering: the degenerate edge at `0` and the edge `0 → 1` both lie over
the degenerate edge of the point and start at `0`. -/
theorem not_isCovering_stdSimplex_one :
    ¬ IsCovering (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) := by
  intro h
  obtain ⟨x, -, hx⟩ := h 1 (SimplexCategory.δ 1) (stdSimplex.const 0 0 _)
    (stdSimplex.const 1 0 _) (Subsingleton.elim _ _)
  have hv : (Δ[1] : SSet.{u}).map (SimplexCategory.δ 1).op (stdSimplex.objEquiv.symm (𝟙 _)) =
      stdSimplex.const 1 0 _ := stdSimplex.ext _ _ fun j => by fin_cases j; rfl
  have h₁ := hx (stdSimplex.const 1 0 _) ⟨Subsingleton.elim _ _, stdSimplex.ext _ _ fun _ => rfl⟩
  have h₂ := hx (stdSimplex.objEquiv.symm (𝟙 _)) ⟨Subsingleton.elim _ _, hv⟩
  have h₃ := congrArg (fun y : (Δ[1] : SSet.{u}) _⦋1⦌ => y 1) (h₁.trans h₂.symm)
  exact absurd h₃ (by decide)

/-- For a group `H` acting on `X`, `N(H ⋉ X) ⟶ BH` is a covering: the lift of a chain of `BH`
from a vertex `x` at position `k` has `j`-th vertex `g_j g_k⁻¹ • x`. -/
theorem isCovering_nerveMap_actionCategory_π {H X : Type} [Group H] [MulAction H X] :
    IsCovering (nerveMap (ActionCategory.π H X)) := by
  intro n i b e _
  exact ⟨liftChain b (i.toOrderHom 0) ((ActionCategory.objEquiv H X).symm (nerveEquiv e)),
    ⟨liftChain_comp_π _ _ _, ComposableArrows.ext₀ (liftChain_obj_self b _ (nerveEquiv e))⟩,
    fun y hy => actionCategory_eq_of_comp_π (hy.1.trans (liftChain_comp_π _ _ _).symm)
      (i.toOrderHom 0) ((congrArg nerveEquiv hy.2).trans (liftChain_obj_self b _ _).symm)⟩

/-- Two self-maps of the total space of a covering over the base agree on a simplex as soon as
they agree on one of its vertices. -/
theorem IsCovering.app_eq_of_app_map_eq {E B : SSet.{u}} {f : E ⟶ B} (hf : IsCovering f)
    {α β : E ⟶ E} (hα : α ≫ f = f) (hβ : β ≫ f = f) {n : ℕ} (i : ⦋0⦌ ⟶ ⦋n⦌) (x : E _⦋n⦌)
    (h : α.app _ (E.map i.op x) = β.app _ (E.map i.op x)) : α.app _ x = β.app _ x := by
  have hα' : ∀ {m : SimplexCategoryᵒᵖ} (y : E.obj m), f.app _ (α.app _ y) = f.app _ y :=
    fun y => congrArg (fun φ => φ.app _ y) hα
  have hβ' : ∀ {m : SimplexCategoryᵒᵖ} (y : E.obj m), f.app _ (β.app _ y) = f.app _ y :=
    fun y => congrArg (fun φ => φ.app _ y) hβ
  obtain ⟨_, _, uniq⟩ := hf n i (f.app _ x) (α.app _ (E.map i.op x)) (by
    rw [hα', ← NatTrans.naturality_apply])
  exact (uniq _ ⟨hα' x, by rw [← NatTrans.naturality_apply]⟩).trans
    (uniq _ ⟨hβ' x, by rw [← NatTrans.naturality_apply, h]⟩).symm

section InitialVertex

variable {E B : SSet.{u}} {f : E ⟶ B}

/-- On a Kan base, unique lifting from the initial vertices gives each edge a reverse along which
the lifts run back: the end of a lift of `γ` starts a lift of `γ'` that ends where the first one
started. -/
theorem exists_reverse_of_existsUnique_initial [KanComplex B]
    (hf : ∀ (n : ℕ) (b : B _⦋n⦌) (e : E _⦋0⦌),
      f.app _ e = B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op b →
      ∃! x : E _⦋n⦌, f.app _ x = b ∧ E.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x = e)
    (γ : B _⦋1⦌) :
    ∃ γ' : B _⦋1⦌, B.δ 1 γ' = B.δ 0 γ ∧ B.δ 0 γ' = B.δ 1 γ ∧
      ∀ x : E _⦋1⦌, f.app _ x = γ →
        ∃ y : E _⦋1⦌, f.app _ y = γ' ∧ E.δ 1 y = E.δ 0 x ∧ E.δ 0 y = E.δ 1 x := by
  obtain ⟨φ, hφ⟩ := horn.IsCompatible.exists_lift_of_kanComplex (X := B) (n := 1) (i := 0)
    (f := fun j _ => if j = 2 then yonedaEquiv.symm γ else yonedaEquiv.symm (B.σ 0 (B.δ 1 γ)))
    (by
      intro j k hj hk hjk
      obtain ⟨rfl, rfl⟩ : j = 1 ∧ k = 2 := by
        revert j k; decide
      apply yonedaEquiv.injective
      simp [stdSimplex.yonedaEquiv_δ_comp]
      exact δ_comp_σ_succ_apply (S := B) 0 _)
  set σ : B _⦋2⦌ := yonedaEquiv φ
  have h₁ : B.δ 1 σ = B.σ 0 (B.δ 1 γ) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, hφ 1 (by decide), if_neg (by decide),
      Equiv.apply_symm_apply]
  have h₂ : B.δ 2 σ = γ := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, hφ 2 (by decide), if_pos rfl, Equiv.apply_symm_apply]
  have h₀₁ : B.δ 1 (B.δ 0 σ) = B.δ 0 γ :=
    ((δ_comp_δ_apply (S := B) (i := 0) (j := 1) (by decide) σ).symm.trans
      (congrArg (B.δ 0) h₂))
  refine ⟨B.δ 0 σ, h₀₁, ?_, fun x hx => ?_⟩
  · exact ((δ_comp_δ_apply (S := B) (i := 0) (j := 0) le_rfl σ).symm.trans
      (congrArg (B.δ 0) h₁)).trans (δ_comp_σ_self_apply (S := B) 0 _)
  have hedge : (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) = SimplexCategory.δ 1 := by
    ext j; fin_cases j; rfl
  have hvert : (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) =
      SimplexCategory.δ 1 ≫ SimplexCategory.δ 2 := by
    ext j; fin_cases j; rfl
  have hnat : ∀ {m : ℕ} (j : Fin (m + 2)) (z : E _⦋m + 1⦌),
      f.app _ (E.δ j z) = B.δ j (f.app _ z) := fun j z =>
    NatTrans.naturality_apply f _ z
  have hz : f.app _ (E.δ 1 x) = B.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op σ := by
    rw [hnat, hx, ← h₂, hvert, op_comp, Functor.map_comp_apply]
    rfl
  obtain ⟨τ, ⟨hτ, hτ₀⟩, -⟩ := hf 2 σ (E.δ 1 x) hz
  rw [hvert, op_comp, Functor.map_comp_apply] at hτ₀
  have hedge₂ : E.δ 2 τ = x := by
    obtain ⟨_, _, huniq⟩ := hf 1 γ (E.δ 1 x) (by rw [hnat, hx, hedge]; rfl)
    exact (huniq _ ⟨by rw [hnat, hτ, h₂], by rw [hedge]; exact hτ₀⟩).trans
      (huniq _ ⟨hx, by rw [hedge]; rfl⟩).symm
  have hedge₁ : E.δ 1 τ = E.σ 0 (E.δ 1 x) := by
    obtain ⟨_, _, huniq⟩ := hf 1 (B.σ 0 (B.δ 1 γ)) (E.δ 1 x) (by
      rw [hnat, hx, hedge]
      exact (δ_comp_σ_succ_apply (S := B) 0 _).symm)
    refine (huniq _ ⟨by rw [hnat, hτ, h₁], ?_⟩).trans (huniq _ ⟨?_, ?_⟩).symm
    · rw [hedge]
      exact (δ_comp_δ_apply (S := E) (i := 1) (j := 1) le_rfl τ).symm.trans hτ₀
    · exact (NatTrans.naturality_apply f (SimplexCategory.σ 0).op _).trans
        (congrArg (B.σ 0) ((hnat 1 x).trans (congrArg (B.δ 1) hx)))
    · rw [hedge]
      exact δ_comp_σ_succ_apply (S := E) 0 _
  refine ⟨E.δ 0 τ, by rw [hnat, hτ], ?_, ?_⟩
  · exact (δ_comp_δ_apply (S := E) (i := 0) (j := 1) (by decide) τ).symm.trans
      (congrArg (E.δ 0) hedge₂)
  · exact ((δ_comp_δ_apply (S := E) (i := 0) (j := 0) le_rfl τ).symm.trans
      (congrArg (E.δ 0) hedge₁)).trans (δ_comp_σ_self_apply (S := E) 0 _)

/-- Over a Kan complex, unique lifting from initial vertices alone makes a covering. -/
theorem isCovering_of_existsUnique_initial [KanComplex B]
    (hf : ∀ (n : ℕ) (b : B _⦋n⦌) (e : E _⦋0⦌),
      f.app _ e = B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op b →
      ∃! x : E _⦋n⦌, f.app _ x = b ∧ E.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x = e) :
    IsCovering f := by
  have hedge : (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) = SimplexCategory.δ 1 := by
    ext j; fin_cases j; rfl
  have hnat : ∀ {m : ℕ} (j : Fin (m + 2)) (z : E _⦋m + 1⦌),
      f.app _ (E.δ j z) = B.δ j (f.app _ z) := fun j z =>
    NatTrans.naturality_apply f _ z
  -- edges lift uniquely from their end
  have hend : ∀ (γ : B _⦋1⦌) (e : E _⦋0⦌), f.app _ e = B.δ 0 γ →
      ∃! x : E _⦋1⦌, f.app _ x = γ ∧ E.δ 0 x = e := by
    intro γ e he
    obtain ⟨γ', h₁', h₀', hγ⟩ := exists_reverse_of_existsUnique_initial hf γ
    obtain ⟨γ'', -, -, hγ'⟩ := exists_reverse_of_existsUnique_initial hf γ'
    obtain ⟨y, ⟨hy, hye⟩, huy⟩ := hf 1 γ' e (by rw [hedge, he, ← h₁']; rfl)
    rw [hedge] at hye
    obtain ⟨x, ⟨hx, hxa⟩, hux⟩ := hf 1 γ (E.δ 0 y) (by rw [hnat, hy, h₀', hedge]; rfl)
    rw [hedge] at hxa
    obtain ⟨y', hy', hy's, hy'e⟩ := hγ x hx
    obtain ⟨z, hz, hzs, hze⟩ := hγ' y hy
    obtain ⟨z', hz', hz's, hz'e⟩ := hγ' y' hy'
    obtain ⟨_, _, huz⟩ := hf 1 γ'' (E.δ 0 y) (by rw [← hzs, hnat, hz, hedge]; rfl)
    have hzz : z = z' := (huz _ ⟨hz, by rw [hedge]; exact hzs⟩).trans
      (huz _ ⟨hz', by rw [hedge]; exact hz's.trans (hy'e.trans hxa)⟩).symm
    refine ⟨x, ⟨hx, ?_⟩, ?_⟩
    · calc E.δ 0 x = E.δ 1 y' := hy's.symm
        _ = E.δ 0 z' := hz'e.symm
        _ = E.δ 0 z := by rw [hzz]
        _ = E.δ 1 y := hze
        _ = e := hye
    · rintro w ⟨hw, hwe⟩
      obtain ⟨yw, hyw, hyws, hywe⟩ := hγ w hw
      have : yw = y := huy _ ⟨hyw, by rw [hedge]; exact hyws.trans hwe⟩
      exact hux _ ⟨hw, by rw [hedge]; exact hywe.symm.trans (congrArg (E.δ 0) this)⟩
  intro n i b e he
  obtain ⟨k, rfl⟩ : ∃ k, i = SimplexCategory.const ⦋0⦌ ⦋n⦌ k :=
    ⟨_, SimplexCategory.eq_const_of_zero i⟩
  let m : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.mkOfLe 0 k (Fin.zero_le k)
  have hm₀ : SimplexCategory.δ 1 ≫ m = SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 := by
    ext j; fin_cases j; rfl
  have hm₁ : SimplexCategory.δ 0 ≫ m = SimplexCategory.const ⦋0⦌ ⦋n⦌ k := by
    ext j; fin_cases j; rfl
  have hv₀ : ∀ {S : SSet.{u}} (z : S _⦋n⦌),
      S.δ 1 (S.map m.op z) = S.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op z := fun z => by
    rw [← hm₀, op_comp, Functor.map_comp_apply]; rfl
  have hv₁ : ∀ {S : SSet.{u}} (z : S _⦋n⦌),
      S.δ 0 (S.map m.op z) = S.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op z := fun z => by
    rw [← hm₁, op_comp, Functor.map_comp_apply]; rfl
  obtain ⟨x, ⟨hx, hxe⟩, hux⟩ := hend (B.map m.op b) e (he.trans (hv₁ b).symm)
  obtain ⟨X, ⟨hX, hX₀⟩, huX⟩ := hf n b (E.δ 1 x) (by rw [hnat, hx, hv₀])
  obtain ⟨_, _, huedge⟩ := hf 1 (B.map m.op b) (E.δ 1 x) (by rw [hnat, hx, hedge]; rfl)
  have hXm : E.map m.op X = x :=
    (huedge _ ⟨by rw [NatTrans.naturality_apply f m.op, hX],
      by rw [hedge]; exact (hv₀ X).trans hX₀⟩).trans (huedge _ ⟨hx, by rw [hedge]; rfl⟩).symm
  refine ⟨X, ⟨hX, (hv₁ X).symm.trans ((congrArg (E.δ 0) hXm).trans hxe)⟩, ?_⟩
  rintro W ⟨hW, hWe⟩
  have hWm : E.map m.op W = x :=
    hux _ ⟨by rw [NatTrans.naturality_apply f m.op, hW], (hv₁ W).trans hWe⟩
  exact huX _ ⟨hW, (hv₀ W).symm.trans (congrArg (E.δ 1) hWm)⟩

/-- The convention of `ConnectedCoverings` at the source's bases: over a Kan complex `T`, in
particular over a classifying space of a finite abelian group, the connected coverings are the
maps from a connected simplicial set with unique lifting from initial vertices. -/
theorem isConnectedCovering_iff_existsUnique_initial [KanComplex B] :
    IsConnectedCovering f ↔ (∀ (n : ℕ) (b : B _⦋n⦌) (e : E _⦋0⦌),
      f.app _ e = B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op b →
      ∃! x : E _⦋n⦌, f.app _ x = b ∧ E.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x = e) ∧
      E.IsConnected :=
  ⟨fun h => ⟨fun n b e he => h.1 n _ b e he, h.2⟩,
    fun h => ⟨isCovering_of_existsUnique_initial h.1, h.2⟩⟩

end InitialVertex

/-- The identity of the point is a connected covering. -/
theorem isConnectedCovering_id_stdSimplex_zero : IsConnectedCovering (𝟙 (Δ[0] : SSet.{u})) :=
  ⟨isCovering_id _, isConnected_stdSimplex_zero⟩

/-- The empty covering of the point is a covering but not a connected covering. -/
theorem not_isConnectedCovering_bot :
    IsCovering (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι ∧
      ¬ IsConnectedCovering (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι :=
  ⟨fun _ _ _ e _ => (Set.notMem_empty _ e.2).elim, fun ⟨_, hc⟩ => by
    obtain ⟨e⟩ := hc.nonempty
    exact Set.notMem_empty _ e.2⟩

/-- `N(H ⋉ H/H₀) ⟶ BH` is a connected covering. -/
theorem isConnectedCovering_nerveMap_actionCategory_quotient {H : Type} [Group H]
    (H₀ : Subgroup H) : IsConnectedCovering (nerveMap (ActionCategory.π H (H ⧸ H₀))) := by
  refine ⟨isCovering_nerveMap_actionCategory_π, (isConnected_iff _).2 ⟨⟨fun a b => ?_⟩, ?_⟩⟩
  · obtain ⟨x, rfl⟩ := π₀.mk_surjective a
    obtain ⟨y, rfl⟩ := π₀.mk_surjective b
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H (nerveEquiv x).back (nerveEquiv y).back
    rw [← nerveEquiv.symm_apply_apply x, ← nerveEquiv.symm_apply_apply y]
    exact π₀.sound (nerve.edgeMk (⟨g, hg⟩ : nerveEquiv x ⟶ nerveEquiv y))
  · exact ⟨nerveEquiv.symm (ActionCategory.objEquiv H (H ⧸ H₀) ((1 : H) : H ⧸ H₀))⟩

/-- `Cov(∅)` is empty: a connected covering has a vertex, which would lie over a vertex of `∅`. -/
theorem isEmpty_connectedCoverings_bot :
    IsEmpty (ConnectedCoverings ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})) :=
  ⟨fun X => by
    obtain ⟨e⟩ := X.property.2.nonempty
    exact Set.notMem_empty _ (X.obj.hom.app _ e).2⟩

/-- `Cov(T)` is Mathlib's full subcategory of `Over T` on the connected coverings. -/
theorem connectedCoverings_eq (T : SSet.{u}) :
    ConnectedCoverings T =
      ObjectProperty.FullSubcategory fun X : Over T => IsConnectedCovering X.hom :=
  rfl

/-- Every object of `Cov(T)` has a vertex, and the identity of the point is an object. -/
theorem connectedCoverings_nonempty {T : SSet.{u}} (X : ConnectedCoverings T) :
    X.obj.left.Nonempty ∧ Nonempty (ConnectedCoverings (Δ[0] : SSet.{u})) :=
  ⟨X.property.2.nonempty, ⟨⟨Over.mk (𝟙 _), isConnectedCovering_id_stdSimplex_zero⟩⟩⟩

/-- `N(H ⋉ H/H₀) ⟶ BH` is an object of `Cov(BH)`. -/
theorem exists_connectedCoverings_actionCategory_quotient {H : Type} [Group H]
    (H₀ : Subgroup H) : ∃ X : ConnectedCoverings (nerve (SingleObj H)),
      X.obj = Over.mk (nerveMap (ActionCategory.π H (H ⧸ H₀))) :=
  ⟨⟨_, isConnectedCovering_nerveMap_actionCategory_quotient H₀⟩, rfl⟩

/-- The identity has the trivial deck group. -/
theorem deckGroup_id_subsingleton (B : SSet.{u}) : Subsingleton (DeckGroup (𝟙 B)) :=
  ⟨fun g g' => Iso.ext (Over.OverMorphism.ext (by
    have h := Over.w g.hom
    have h' := Over.w g'.hom
    exact ((Category.comp_id _).symm.trans h).trans ((Category.comp_id _).symm.trans h').symm))⟩

/-- The universal cover of `B(ℤ/2)` has a nontrivial deck group. -/
theorem deckGroup_universalCover_nontrivial :
    Nontrivial (DeckGroup (nerveMap (ActionCategory.π Z2 Z2))) := by
  refine ⟨⟨deckSwap, 1, fun h => ?_⟩⟩
  have h₁ : ((1 : Z2) * Multiplicative.ofAdd 1 : Z2) = 1 :=
    congrArg (fun g : DeckGroup (nerveMap (ActionCategory.π Z2 Z2)) =>
      ((g.hom.left.app (op ⦋0⦌) (ComposableArrows.mk₀ ((1 : Z2) : ActionCategory Z2 Z2))).obj
        0).back) h
  exact absurd h₁ (by decide)

/-- A deck transformation of the universal cover of `B(ℤ/2)` is fixed by its value at the
vertex `1`. -/
theorem deckGroup_universalCover_ext {g g' : DeckGroup (nerveMap (ActionCategory.π Z2 Z2))}
    (h : g.hom.left.app (op ⦋0⦌) vertexOne = g'.hom.left.app (op ⦋0⦌) vertexOne) :
    g = g' := by
  have hc := isCovering_nerveMap_actionCategory_π (H := Z2) (X := Z2)
  have hv : ∀ v, g.hom.left.app (op ⦋0⦌) v = g'.hom.left.app (op ⦋0⦌) v := fun v => by
    let a : ActionCategory Z2 Z2 := nerveEquiv v
    let φ : vertexOne.obj 0 ⟶ a :=
      ⟨a.back, by show a.back • (1 : Z2) = a.back; rw [smul_eq_mul, mul_one]⟩
    have he := IsCovering.app_eq_of_app_map_eq hc (Over.w g.hom) (Over.w g'.hom)
      (SimplexCategory.δ 1) (ComposableArrows.mk₁ φ) (by
        rw [show (nerve (ActionCategory Z2 Z2)).map (SimplexCategory.δ 1).op
          (ComposableArrows.mk₁ φ) = vertexOne from ComposableArrows.ext₀ rfl]
        exact h)
    have h₀ : (nerve (ActionCategory Z2 Z2)).map (SimplexCategory.δ 0).op
        (ComposableArrows.mk₁ φ) = v := ComposableArrows.ext₀ rfl
    rw [← h₀]
    exact (ConcreteCategory.congr_hom (g.hom.left.naturality (SimplexCategory.δ 0).op) _).trans
      ((congrArg (fun y => (nerve (ActionCategory Z2 Z2)).map (SimplexCategory.δ 0).op y)
        he).trans
        (ConcreteCategory.congr_hom (g'.hom.left.naturality (SimplexCategory.δ 0).op) _).symm)
  exact Iso.ext (Over.OverMorphism.ext (by
    ext n x
    obtain ⟨n⟩ := n
    induction n using SimplexCategory.rec with | _ n =>
    exact IsCovering.app_eq_of_app_map_eq hc (Over.w g.hom) (Over.w g'.hom)
      (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0) x (hv _)))

/-- The universal cover of `B(ℤ/2)` has a deck group of exactly two elements. -/
theorem card_deckGroup_universalCover :
    Nat.card (DeckGroup (nerveMap (ActionCategory.π Z2 Z2))) = 2 := by
  let F : DeckGroup (nerveMap (ActionCategory.π Z2 Z2)) → Z2 :=
    fun g => (nerveEquiv (g.hom.left.app (op ⦋0⦌) vertexOne)).back
  have hF : Function.Injective F := fun g g' h => deckGroup_universalCover_ext (by
    apply nerveEquiv.injective
    rw [← ActionCategory.back_coe (nerveEquiv (g.hom.left.app (op ⦋0⦌) vertexOne)),
      ← ActionCategory.back_coe (nerveEquiv (g'.hom.left.app (op ⦋0⦌) vertexOne))]
    exact congrArg _ h)
  have : Finite (DeckGroup (nerveMap (ActionCategory.π Z2 Z2))) := Finite.of_injective F hF
  have := deckGroup_universalCover_nontrivial
  have h₁ := Finite.one_lt_card (α := DeckGroup (nerveMap (ActionCategory.π Z2 Z2)))
  have h₂ := Nat.card_le_card_of_injective F hF
  have h₃ : Nat.card Z2 = 2 := by rw [Nat.card_eq_fintype_card]; rfl
  omega

/-- The deck group of the universal cover `N(ℤ/2 ⋉ ℤ/2) ⟶ B(ℤ/2)`, with `ℤ/2` written out, is
nontrivial; automorphisms over the total space instead of over the base would give the trivial
group. Catalogue: qt-def-deck-group-of-a-covering-of-a-classifying-space. -/
theorem nontrivial_deckGroup_nerveMap_π_multiplicative_zmod_two :
    Nontrivial (DeckGroup (nerveMap (ActionCategory.π (Multiplicative (ZMod 2))
      (Multiplicative (ZMod 2))))) :=
  deckGroup_universalCover_nontrivial

/-- `ofFunctor F` sends an arrow `φ` of `K` to an edge of `S` with underlying map `F φ`. -/
theorem ofFunctor_edgeMap {K : Type (u + 1)} [SmallCategory K]
    (F : K ⥤ ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y) {k k' : K}
    (φ : k ⟶ k') :
    kanComplexNerve.edgeMap ((kanComplexNerve.ofFunctor F).app (op ⦋1⦌)
      (ComposableArrows.mk₁ φ)) = (F.map φ).hom :=
  congrArg InducedCategory.Hom.hom ((SimplicialCategory.homEquiv' _ _).symm_apply_apply (F.map φ))

/-- `ofFunctor F` sends a vertex `k` to `kanComplexNerve.vertexOf (F k)`. -/
theorem ofFunctor_app_mk₀ {K : Type (u + 1)} [SmallCategory K]
    (F : K ⥤ ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y) (k : K) :
    (kanComplexNerve.ofFunctor F).app (op ⦋0⦌) (ComposableArrows.mk₀ k) =
      kanComplexNerve.vertexOf (F.obj k) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  obtain ⟨⟨i⟩⟩ := i
  obtain ⟨⟨j⟩⟩ := j
  obtain rfl : i = j := Subsingleton.elim (α := Fin 1) _ _
  erw [eqToHom_refl, Category.comp_id]
  ext d x
  have : Subsingleton (SimplicialThickening.mk (ULift.up.{u} i) ⟶ ⟨⟨i⟩⟩) :=
    ⟨fun p q => SimplicialThickening.Path.ext (Set.ext fun t => by
      obtain rfl : t = ⟨i⟩ := Subsingleton.elim (α := ULift.{u} (Fin 1)) _ _
      exact iff_of_true p.left q.left)⟩
  change (CoherentNerve.constMap _ _ _).app d x = _
  rw [CoherentNerve.constMap_app _ _ _ le_rfl]
  exact (congrArg (fun f => (SimplicialCategory.sHom (F.obj k) (F.obj k)).map
    (d.unop.const ⦋0⦌ 0).op (SimplicialCategory.homEquiv' _ _ f)) (F.map_id k)).trans
    ((congrArg ((SimplicialCategory.sHom (F.obj k) (F.obj k)).map (d.unop.const ⦋0⦌ 0).op)
      (CoherentNerve.homEquiv'_id (F.obj k))).trans
      (NatTrans.naturality_apply (eId SSet.{u} (F.obj k)) (d.unop.const ⦋0⦌ 0).op
        PUnit.unit).symm)

end SSet

end

end DeckSanity

section DeckCoveringClause

universe u v

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace SSet

/-- The point `Δ[0]` is a Kan complex. -/
instance kanComplex_stdSimplex_zero : KanComplex (Δ[0] : SSet.{u}) := by
  have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
    isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
  infer_instance

/-- The nerve `BH` of a group is a Kan complex. -/
instance kanComplex_nerve_singleObj (H : Type u) [Group H] : KanComplex (nerve (SingleObj H)) :=
  HigherCat.kanComplex_nerve_of_groupoid _

/-- The point `Δ[0] ⟶ B(ℤ/2)` at the unique vertex. -/
def pointToBZ2 : (Δ[0] : SSet.{0}) ⟶ nerve (SingleObj Z2) :=
  const (nerveEquiv.symm (SingleObj.star _))

/-- The point into `B(ℤ/2)` is not a covering: the edge of the generator has no lift. -/
theorem not_isCovering_pointToBZ2 : ¬ IsCovering pointToBZ2 := by
  intro h
  obtain ⟨x, ⟨hx, -⟩, -⟩ := h 1 (SimplexCategory.δ 1)
    (ComposableArrows.mk₁ (show SingleObj.star Z2 ⟶ SingleObj.star Z2 from
      (Multiplicative.ofAdd (1 : ZMod 2) : Z2))) (stdSimplex.obj₀Equiv.symm 0)
    (ComposableArrows.ext₀ rfl)
  have h₁ : (1 : Z2) = Multiplicative.ofAdd (1 : ZMod 2) :=
    congrArg (fun c : ComposableArrows (SingleObj Z2) 1 => (c.map' 0 1 : Z2)) hx
  exact absurd h₁ (by decide)

/-- The deck group of the point into `B(ℤ/2)` is trivial. -/
theorem subsingleton_deckGroup_pointToBZ2 : Subsingleton (DeckGroup pointToBZ2) :=
  ⟨fun _ _ => Iso.ext (Over.OverMorphism.ext (stdSimplex.isTerminalObj₀.hom_ext _ _))⟩

/-- A separating example: the point into `B(ℤ/2)`, whose deck group is trivial though `ℤ/2` is not,
is not a connected covering. So for a map that is no covering the deck group need not be the
quotient of `H`.
Catalogue: qt-def-deck-group-of-a-covering-of-a-classifying-space. -/
theorem not_isConnectedCovering_pointToBZ2 :
    ¬ IsConnectedCovering pointToBZ2 ∧ Subsingleton (DeckGroup pointToBZ2) ∧ Nontrivial Z2 :=
  ⟨fun h => not_isCovering_pointToBZ2 h.1, subsingleton_deckGroup_pointToBZ2,
    ⟨⟨1, Multiplicative.ofAdd 1, by decide⟩⟩⟩

/-- The projection `T_{/X} ⟶ T` is the first projection of the pullback `T ×_{OS} OS_{/X}`. -/
theorem Orbispace.over.π_eq_pullback_fst (X : Orbispace.{u}) :
    Orbispace.over.π X = pullback.fst (Subcomplex.ι finiteAbelianClassifyingSpaces.{u} ≫
      representedOrbispace) (overCategory.π (yonedaEquiv.symm X)) :=
  rfl

end SSet

end

end DeckCoveringClause

section DeckStrictModel

universe u

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace SSet

/-- Over the point, both ends of an edge of a covering's total space agree: the edge and
the degenerate edge at its source both lift the one edge of the point from that source. -/
theorem covering_stdSimplex_zero_edge_ends {E : SSet.{u}} {p : E ⟶ Δ[0]} (hp : IsCovering p)
    (x : E _⦋1⦌) : E.δ 1 x = E.δ 0 x := by
  obtain ⟨_, _, uniq⟩ := hp 1 (SimplexCategory.δ 1) (p.app _ x) (E.δ 1 x)
    (Subsingleton.elim _ _)
  have h₁ : x = E.σ 0 (E.δ 1 x) :=
    (uniq x ⟨rfl, rfl⟩).trans
      (uniq _ ⟨Subsingleton.elim _ _, SSet.δ_comp_σ_succ_apply (S := E) 0 _⟩).symm
  calc E.δ 1 x = E.δ 0 (E.σ 0 (E.δ 1 x)) := (SSet.δ_comp_σ_self_apply (S := E) 0 _).symm
    _ = E.δ 0 x := by rw [← h₁]

/-- Over the point, the connected total space of a covering has one vertex. -/
theorem covering_stdSimplex_zero_vertex_eq {E : SSet.{u}} {p : E ⟶ Δ[0]} (hp : IsCovering p)
    [E.IsConnected] (a b : E _⦋0⦌) : a = b :=
  congrArg (π₀.lift (id : E _⦋0⦌ → E _⦋0⦌) fun _ _ e =>
    e.src_eq.symm.trans ((covering_stdSimplex_zero_edge_ends hp e.edge).trans e.tgt_eq))
    (Subsingleton.elim (π₀.mk a) (π₀.mk b))

/-- Two maps into the total space of a covering, over the same map to the base, agree as
soon as they agree on vertices. -/
theorem IsCovering.hom_ext_of_vertices {E E' B : SSet.{u}} {p : E ⟶ B} {q : E' ⟶ B}
    (hq : IsCovering q) {α β : E ⟶ E'} (hα : α ≫ q = p) (hβ : β ≫ q = p)
    (h : ∀ v : E _⦋0⦌, α.app _ v = β.app _ v) : α = β := by
  have hα' : ∀ {m : SimplexCategoryᵒᵖ} (y : E.obj m), q.app _ (α.app _ y) = p.app _ y :=
    fun y => congrArg (fun φ => φ.app _ y) hα
  have hβ' : ∀ {m : SimplexCategoryᵒᵖ} (y : E.obj m), q.app _ (β.app _ y) = p.app _ y :=
    fun y => congrArg (fun φ => φ.app _ y) hβ
  ext m x
  induction m using Opposite.rec with | op m => ?_
  induction m using SimplexCategory.rec with | _ n => ?_
  obtain ⟨_, _, uniq⟩ := hq n (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0) (p.app _ x)
    (α.app _ (E.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x)) (by
      rw [hα', ← NatTrans.naturality_apply])
  exact (uniq _ ⟨hα' x, by rw [← NatTrans.naturality_apply]⟩).trans
    (uniq _ ⟨hβ' x, by rw [← NatTrans.naturality_apply, h]⟩).symm

/-- The functor of action groupoids of an equivariant map. -/
def actionCategoryMapOfEquivariant {H : Type} [Group H] {A B : Type} [MulAction H A]
    [MulAction H B] (ψ : A →[H] B) : ActionCategory H A ⥤ ActionCategory H B where
  obj x := (ψ x.back : ActionCategory H B)
  map {x y} f := ⟨f.val, by
    show f.val • ψ x.back = ψ y.back
    rw [← map_smul]
    exact congrArg ψ f.2⟩

/-- The map on vertices of a map of nerves of action groupoids. -/
def nerveVertexMap {H : Type} [Group H] {A B : Type} [MulAction H A] [MulAction H B]
    (φ : nerve (ActionCategory H A) ⟶ nerve (ActionCategory H B)) (a : A) : B :=
  (nerveEquiv (φ.app (op ⦋0⦌) (nerveEquiv.symm (a : ActionCategory H A)))).back

/-- A map of nerves of action groupoids over `BH` is equivariant on vertices: the edge
`a ⟶ g • a`, labelled `g`, goes to an edge labelled `g`. -/
theorem nerveVertexMap_smul {H : Type} [Group H] {A B : Type} [MulAction H A] [MulAction H B]
    (φ : nerve (ActionCategory H A) ⟶ nerve (ActionCategory H B))
    (hφ : φ ≫ nerveMap (ActionCategory.π H B) = nerveMap (ActionCategory.π H A)) (g : H)
    (a : A) : nerveVertexMap φ (g • a) = g • nerveVertexMap φ a := by
  let e : ComposableArrows (ActionCategory H A) 1 :=
    ComposableArrows.mk₁ (X₀ := (a : ActionCategory H A))
      (X₁ := ((g • a : A) : ActionCategory H A)) ⟨g, rfl⟩
  let y := φ.app (op ⦋1⦌) e
  have hy : y ⋙ ActionCategory.π H B = e ⋙ ActionCategory.π H A :=
    congrArg (fun ψ => ψ.app (op ⦋1⦌) e) hφ
  have hval : (y.map' 0 1).val = g := by
    have hm := Functor.congr_hom hy (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
    simp only [Functor.comp_map, ActionCategory.π_map, eqToHom_refl, Category.id_comp,
      Category.comp_id] at hm
    exact hm
  have h0 : (nerveEquiv (φ.app (op ⦋0⦌) (nerveEquiv.symm (a : ActionCategory H A)))) =
      y.obj 0 := by
    have he : (nerve (ActionCategory H A)).map (SimplexCategory.δ (1 : Fin 2)).op e =
        (nerveEquiv (C := ActionCategory H A)).symm (ActionCategory.objEquiv H A a) :=
      ComposableArrows.ext₀ rfl
    have := NatTrans.naturality_apply φ (SimplexCategory.δ (1 : Fin 2)).op e
    rw [he] at this
    exact congrArg (nerveEquiv (C := ActionCategory H B)) this
  have h1 : (nerveEquiv (φ.app (op ⦋0⦌)
      (nerveEquiv.symm ((g • a : A) : ActionCategory H A)))) = y.obj 1 := by
    have he : (nerve (ActionCategory H A)).map (SimplexCategory.δ (0 : Fin 2)).op e =
        (nerveEquiv (C := ActionCategory H A)).symm (ActionCategory.objEquiv H A (g • a)) :=
      ComposableArrows.ext₀ rfl
    have := NatTrans.naturality_apply φ (SimplexCategory.δ (0 : Fin 2)).op e
    rw [he] at this
    exact congrArg (nerveEquiv (C := ActionCategory H B)) this
  have hp := (y.map' 0 1).prop
  rw [hval] at hp
  unfold nerveVertexMap
  rw [h0, h1]
  exact hp.symm

/-- For a covering with connected total space, a deck transformation is fixed by its value at one
vertex, so the deck group embeds in the fibre through that vertex. -/
theorem deckGroup_ext_vertex {E B : SSet.{u}} {f : E ⟶ B} (hf : IsConnectedCovering f)
    (v : E _⦋0⦌) {g g' : DeckGroup f} (h : g.hom.left.app _ v = g'.hom.left.app _ v) : g = g' := by
  refine Iso.ext (Over.OverMorphism.ext
    (IsCovering.hom_ext_of_vertices hf.1 (Over.w g.hom) (Over.w g'.hom) fun w => ?_))
  have : E.IsConnected := hf.2
  let agree : E _⦋0⦌ → Prop := fun w => g.hom.left.app _ w = g'.hom.left.app _ w
  have hedge : ∀ x y : E _⦋0⦌, ∀ e : Edge x y, agree x = agree y := fun x y e => by
    have step : ∀ (i : Fin 2) (z : E _⦋0⦌), E.map (SimplexCategory.δ i).op e.edge = z →
        agree z → g.hom.left.app _ e.edge = g'.hom.left.app _ e.edge := fun i z hz hzz =>
      IsCovering.app_eq_of_app_map_eq hf.1 (Over.w g.hom) (Over.w g'.hom) _ _
        (by rw [hz]; exact hzz)
    have back : ∀ (i : Fin 2) (z : E _⦋0⦌), E.map (SimplexCategory.δ i).op e.edge = z →
        g.hom.left.app _ e.edge = g'.hom.left.app _ e.edge → agree z := fun i z hz he => by
      rw [← hz]
      exact (NatTrans.naturality_apply _ _ _).trans ((congrArg _ he).trans
        (NatTrans.naturality_apply _ _ _).symm)
    exact propext ⟨fun hx => back 0 y e.tgt_eq (step 1 x e.src_eq hx),
      fun hy => back 1 x e.src_eq (step 0 y e.tgt_eq hy)⟩
  exact (congrArg (π₀.lift agree hedge) (Subsingleton.elim (π₀.mk v) (π₀.mk w))).mp h

/-- Every object of `Cov(Δ[0])` is an isomorphism onto the point: over the point a strict
connected covering has one vertex, and then one simplex in each degree.
Catalogue: qt-def-category-of-connected-coverings-of-a-classifying-space. -/
theorem connectedCoverings_stdSimplex_zero_isIso (X : ConnectedCoverings (Δ[0] : SSet.{u})) :
    IsIso X.obj.hom := by
  obtain ⟨hp, hc⟩ := X.property
  have : ∀ n : SimplexCategoryᵒᵖ, IsIso (X.obj.hom.app n) := fun n => by
    induction n using Opposite.rec with | op n => ?_
    induction n using SimplexCategory.rec with | _ n => ?_
    rw [isIso_iff_bijective]
    obtain ⟨e⟩ := hc.nonempty
    refine ⟨fun x y _ => ?_, fun b => ?_⟩
    · obtain ⟨_, _, uniq⟩ := hp n (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0) (X.obj.hom.app _ x)
        (X.obj.left.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x) (Subsingleton.elim _ _)
      exact (uniq x ⟨rfl, rfl⟩).trans (uniq y ⟨Subsingleton.elim _ _,
        covering_stdSimplex_zero_vertex_eq (E := X.obj.left) hp _ _⟩).symm
    · obtain ⟨x, ⟨hx, -⟩, -⟩ := hp n (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0) b e
        (Subsingleton.elim _ _)
      exact ⟨x, hx⟩
  exact NatIso.isIso_of_isIso_app _

/-- No map of the point into `B(ℤ/2)` is a strict covering: the edge of the generator has no
lift, although the point is injective on `π₁`: the strict model takes no such map as it is.
Catalogue: qt-def-category-of-connected-coverings-of-a-classifying-space. -/
theorem not_isCovering_stdSimplex_zero_nerve (f : (Δ[0] : SSet.{0}) ⟶ nerve (SingleObj Z2)) :
    ¬ IsCovering f := by
  obtain rfl : f = pointToBZ2 := yonedaEquiv.injective (ComposableArrows.ext₀ rfl)
  exact not_isCovering_pointToBZ2

/-- On the orbit objects `N(H ⋉ H/H₀) ⟶ BH` of `Cov(BH)`, maps over `BH` are the `H`-maps
`H/H₀ ⟶ H/H₁`: the morphism part of `Cov(BH) ≌ Orbit(H)` at these objects, by vertices.
Catalogue: qt-def-category-of-connected-coverings-of-a-classifying-space. -/
theorem hom_orbit_equiv {H : Type} [Group H] (H₀ H₁ : Subgroup H) :
    Nonempty ((Over.mk (nerveMap (ActionCategory.π H (H ⧸ H₀))) ⟶
      Over.mk (nerveMap (ActionCategory.π H (H ⧸ H₁)))) ≃ ((H ⧸ H₀) →[H] (H ⧸ H₁))) :=
  ⟨{ toFun := fun φ =>
        { toFun := nerveVertexMap φ.left
          map_smul' := nerveVertexMap_smul φ.left (Over.w φ) }
     invFun := fun ψ => Over.homMk (nerveMap (actionCategoryMapOfEquivariant ψ)) rfl
     left_inv := fun φ => by
        ext : 1
        refine (IsCovering.hom_ext_of_vertices isCovering_nerveMap_actionCategory_π
          (p := nerveMap (ActionCategory.π H (H ⧸ H₀))) rfl (Over.w φ) fun v => ?_)
        have hv : (nerveEquiv (C := ActionCategory H (H ⧸ H₀))).symm
            (ActionCategory.objEquiv H (H ⧸ H₀)
              (ActionCategory.back (nerveEquiv (C := ActionCategory H (H ⧸ H₀)) v))) = v :=
          ComposableArrows.ext₀ (ActionCategory.back_coe _)
        refine ComposableArrows.ext₀ ?_
        exact (ActionCategory.back_coe _).trans
          (congrArg (fun w => nerveEquiv (C := ActionCategory H (H ⧸ H₁))
            (φ.left.app (op ⦋0⦌) w)) hv)
     right_inv := fun ψ => rfl }⟩

/-- Translation of the cosets of an abelian group by `q`, as an equivariant map. -/
def translateCoset {H : Type} [CommGroup H] (H₀ : Subgroup H) (q : H ⧸ H₀) :
    (H ⧸ H₀) →[H] (H ⧸ H₀) where
  toFun a := a * q
  map_smul' h a := by
    induction a using QuotientGroup.induction_on with | H x => ?_
    induction q using QuotientGroup.induction_on with | H y => ?_
    exact congrArg _ (mul_assoc h x y)

/-- A map over `BH` of the covering by cosets is translation by its value at the trivial
coset. -/
theorem nerveVertexMap_eq_mul {H : Type} [CommGroup H] (H₀ : Subgroup H)
    (φ : nerve (ActionCategory H (H ⧸ H₀)) ⟶ nerve (ActionCategory H (H ⧸ H₀)))
    (hφ : φ ≫ nerveMap (ActionCategory.π H (H ⧸ H₀)) = nerveMap (ActionCategory.π H (H ⧸ H₀)))
    (a : H ⧸ H₀) : nerveVertexMap φ a = a * nerveVertexMap φ 1 := by
  induction a using QuotientGroup.induction_on with | H x => ?_
  have h1 : (x : H ⧸ H₀) = x • (1 : H ⧸ H₀) :=
    congrArg QuotientGroup.mk (mul_one x).symm
  conv_lhs => rw [h1, nerveVertexMap_smul φ hφ]
  generalize nerveVertexMap φ 1 = b
  induction b using QuotientGroup.induction_on with | H y => ?_
  rfl

/-- Maps over `BH` of the covering by cosets are fixed by their value at the trivial
coset. -/
theorem eq_of_nerveVertexMap_one {H : Type} [CommGroup H] (H₀ : Subgroup H)
    {φ ψ : nerve (ActionCategory H (H ⧸ H₀)) ⟶ nerve (ActionCategory H (H ⧸ H₀))}
    (hφ : φ ≫ nerveMap (ActionCategory.π H (H ⧸ H₀)) = nerveMap (ActionCategory.π H (H ⧸ H₀)))
    (hψ : ψ ≫ nerveMap (ActionCategory.π H (H ⧸ H₀)) = nerveMap (ActionCategory.π H (H ⧸ H₀)))
    (h : nerveVertexMap φ 1 = nerveVertexMap ψ 1) : φ = ψ := by
  refine IsCovering.hom_ext_of_vertices isCovering_nerveMap_actionCategory_π hφ hψ fun v => ?_
  have hv : (nerveEquiv (C := ActionCategory H (H ⧸ H₀))).symm
      (ActionCategory.objEquiv H (H ⧸ H₀) (nerveEquiv v).back) = v :=
    ComposableArrows.ext₀ (ActionCategory.back_coe _)
  have e := (nerveVertexMap_eq_mul H₀ φ hφ (nerveEquiv v).back).trans
    ((congrArg (_ * ·) h).trans (nerveVertexMap_eq_mul H₀ ψ hψ (nerveEquiv v).back).symm)
  rw [← hv]
  refine (nerveEquiv (C := ActionCategory H (H ⧸ H₀))).injective ?_
  exact (ActionCategory.back_coe _).symm.trans
    ((congrArg (fun b : H ⧸ H₀ => (b : ActionCategory H (H ⧸ H₀))) e).trans
      (ActionCategory.back_coe _))

/-- For an abelian group `H` and a subgroup `H₀`, the deck group of the connected
covering `N(H ⋉ H/H₀) ⟶ BH` is the quotient group `H/H₀`, by the value at the trivial coset. -/
theorem deckGroup_mulEquiv_quotient {H : Type} [CommGroup H] (H₀ : Subgroup H) :
    Nonempty (DeckGroup (nerveMap (ActionCategory.π H (H ⧸ H₀))) ≃* H ⧸ H₀) := by
  let T : H ⧸ H₀ → (nerve (ActionCategory H (H ⧸ H₀)) ⟶ nerve (ActionCategory H (H ⧸ H₀))) :=
    fun q => nerveMap (actionCategoryMapOfEquivariant (translateCoset H₀ q))
  have hT : ∀ q, T q ≫ nerveMap (ActionCategory.π H (H ⧸ H₀)) =
      nerveMap (ActionCategory.π H (H ⧸ H₀)) := fun q => rfl
  let G : H ⧸ H₀ → DeckGroup (nerveMap (ActionCategory.π H (H ⧸ H₀))) := fun q => Over.isoMk
    { hom := T q
      inv := T q⁻¹
      hom_inv_id := eq_of_nerveVertexMap_one H₀
        (by rw [Category.assoc, hT, hT]) (Category.id_comp _)
        (show (1 : H ⧸ H₀) * q * q⁻¹ = 1 by rw [one_mul, mul_inv_cancel])
      inv_hom_id := eq_of_nerveVertexMap_one H₀
        (by rw [Category.assoc, hT, hT]) (Category.id_comp _)
        (show (1 : H ⧸ H₀) * q⁻¹ * q = 1 by rw [one_mul, inv_mul_cancel]) } (hT q)
  exact ⟨{
    toFun := fun g => nerveVertexMap g.hom.left 1
    invFun := G
    left_inv := fun g => Iso.ext (Over.OverMorphism.ext
      (eq_of_nerveVertexMap_one H₀ (hT _) (Over.w g.hom) (one_mul _)))
    right_inv := fun q => one_mul q
    map_mul' := fun g g' => by
      have hc : nerveVertexMap (g * g').hom.left 1 =
          nerveVertexMap g.hom.left (nerveVertexMap g'.hom.left 1) := by
        refine congrArg (fun w : (nerve (ActionCategory H (H ⧸ H₀))) _⦋0⦌ =>
          (nerveEquiv (C := ActionCategory H (H ⧸ H₀)) (g.hom.left.app (op ⦋0⦌) w)).back) ?_
        exact ComposableArrows.ext₀ (ActionCategory.back_coe (M := H) (X := H ⧸ H₀) _).symm
      rw [hc, nerveVertexMap_eq_mul H₀ _ (Over.w g.hom), mul_comm] }⟩

end SSet

end

end DeckStrictModel

section DeckInitialVertex

universe u

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace SSet

namespace VertexLift

/-- In a Kan complex, two edges with one target are the faces `d₀` and `d₁` of a
triangle (the horn `Λ[2, 2]` is filled). -/
theorem exists_triangle_of_target_eq {B : SSet.{u}} [KanComplex B] (g d : B _⦋1⦌)
    (h : B.δ 0 g = B.δ 0 d) : ∃ s : B _⦋2⦌, B.δ 0 s = g ∧ B.δ 1 s = d := by
  let fam : ∀ j : Fin 3, j ≠ 2 → ((Δ[1] : SSet.{u}) ⟶ B) := fun j _ =>
    if j = 0 then yonedaEquiv.symm g else yonedaEquiv.symm d
  have hfam : horn.IsCompatible fam := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 1 := by revert j k; decide
    show stdSimplex.δ 0 ≫ yonedaEquiv.symm g = stdSimplex.δ 0 ≫ yonedaEquiv.symm d
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, h]
  obtain ⟨φ, hφ⟩ := hfam.exists_lift_of_kanComplex
  refine ⟨yonedaEquiv φ, ?_, ?_⟩
  · have := congrArg yonedaEquiv (hφ 0 (by decide))
    rw [stdSimplex.yonedaEquiv_δ_comp] at this
    exact this.trans (yonedaEquiv.apply_symm_apply g)
  · have := congrArg yonedaEquiv (hφ 1 (by decide))
    rw [stdSimplex.yonedaEquiv_δ_comp] at this
    exact this.trans (yonedaEquiv.apply_symm_apply d)

/-- In a Kan complex, two edges with one source are the faces `d₂` and `d₁` of a
triangle (the horn `Λ[2, 0]` is filled). -/
theorem exists_triangle_of_source_eq {B : SSet.{u}} [KanComplex B] (g d : B _⦋1⦌)
    (h : B.δ 1 g = B.δ 1 d) : ∃ s : B _⦋2⦌, B.δ 2 s = g ∧ B.δ 1 s = d := by
  let fam : ∀ j : Fin 3, j ≠ 0 → ((Δ[1] : SSet.{u}) ⟶ B) := fun j _ =>
    if j = 2 then yonedaEquiv.symm g else yonedaEquiv.symm d
  have hfam : horn.IsCompatible fam := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    obtain ⟨rfl, rfl⟩ : j = 1 ∧ k = 2 := by revert j k; decide
    show stdSimplex.δ 1 ≫ yonedaEquiv.symm d = stdSimplex.δ 1 ≫ yonedaEquiv.symm g
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, h]
  obtain ⟨φ, hφ⟩ := hfam.exists_lift_of_kanComplex
  refine ⟨yonedaEquiv φ, ?_, ?_⟩
  · have := congrArg yonedaEquiv (hφ 2 (by decide))
    rw [stdSimplex.yonedaEquiv_δ_comp] at this
    exact this.trans (yonedaEquiv.apply_symm_apply g)
  · have := congrArg yonedaEquiv (hφ 1 (by decide))
    rw [stdSimplex.yonedaEquiv_δ_comp] at this
    exact this.trans (yonedaEquiv.apply_symm_apply d)

/-- The initial vertex of a triangle, through its faces `d₂` and `d₁`. -/
theorem δ_one_δ_two {X : SSet.{u}} (τ : X _⦋2⦌) : X.δ 1 (X.δ 2 τ) = X.δ 1 (X.δ 1 τ) :=
  SSet.δ_comp_δ_apply (S := X) (i := 1) (j := 1) le_rfl τ

/-- The middle vertex of a triangle, through its faces `d₂` and `d₀`. -/
theorem δ_zero_δ_two {X : SSet.{u}} (τ : X _⦋2⦌) : X.δ 0 (X.δ 2 τ) = X.δ 1 (X.δ 0 τ) :=
  SSet.δ_comp_δ_apply (S := X) (i := 0) (j := 1) (by decide) τ

/-- The final vertex of a triangle, through its faces `d₁` and `d₀`. -/
theorem δ_zero_δ_one {X : SSet.{u}} (τ : X _⦋2⦌) : X.δ 0 (X.δ 1 τ) = X.δ 0 (X.δ 0 τ) :=
  SSet.δ_comp_δ_apply (S := X) (i := 0) (j := 0) le_rfl τ

/-- The initial vertex of an edge is its face `d₁`. -/
theorem map_const_zero_one {X : SSet.{u}} (x : X _⦋1⦌) :
    X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op x = X.δ 1 x := by
  rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 by decide]; rfl

/-- The initial vertex of a triangle is the initial vertex of its face `d₂`. -/
theorem map_const_zero_two {X : SSet.{u}} (s : X _⦋2⦌) :
    X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op s = X.δ 1 (X.δ 2 s) := by
  rw [show SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 = SimplexCategory.δ 1 ≫ SimplexCategory.δ 2 by decide,
    op_comp, Functor.map_comp_apply]; rfl

/-- The edge of a simplex from its initial vertex to its `j`-th vertex starts at the
initial vertex. -/
theorem δ_one_map_mkOfLe {X : SSet.{u}} {n : ℕ} (j : Fin (n + 1)) (y : X _⦋n⦌) :
    X.δ 1 (X.map (SimplexCategory.mkOfLe 0 j (Fin.zero_le j)).op y) =
      X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op y := by
  show X.map (SimplexCategory.δ 1).op (X.map _ y) = _
  rw [← Functor.map_comp_apply, ← op_comp,
    SimplexCategory.eq_const_of_zero (SimplexCategory.δ 1 ≫ SimplexCategory.mkOfLe 0 j _)]
  rfl

/-- The edge of a simplex from its initial vertex to its `j`-th vertex ends at the
`j`-th vertex. -/
theorem δ_zero_map_mkOfLe {X : SSet.{u}} {n : ℕ} (j : Fin (n + 1)) (y : X _⦋n⦌) :
    X.δ 0 (X.map (SimplexCategory.mkOfLe 0 j (Fin.zero_le j)).op y) =
      X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op y := by
  show X.map (SimplexCategory.δ 0).op (X.map _ y) = _
  rw [← Functor.map_comp_apply, ← op_comp,
    SimplexCategory.eq_const_of_zero (SimplexCategory.δ 0 ≫ SimplexCategory.mkOfLe 0 j _)]
  rfl

section Lifting

variable {E B : SSet.{u}} {f : E ⟶ B}
  (H1 : ∀ (g : B _⦋1⦌) (e : E _⦋0⦌), f.app _ e = B.δ 1 g →
    ∃! x : E _⦋1⦌, f.app _ x = g ∧ E.δ 1 x = e)
  (H2 : ∀ (s : B _⦋2⦌) (e : E _⦋0⦌), f.app _ e = B.δ 1 (B.δ 2 s) →
    ∃ τ : E _⦋2⦌, f.app _ τ = s ∧ E.δ 1 (E.δ 2 τ) = e)

include H1 in
/-- Where edges lift uniquely from their initial vertex, the lift of a degenerate edge
is degenerate. -/
theorem eq_σ_of_app_eq_σ {e : E _⦋0⦌} {x : E _⦋1⦌}
    (hx : f.app _ x = B.σ 0 (f.app _ e)) (hx0 : E.δ 1 x = e) : x = E.σ 0 e := by
  obtain ⟨_, _, uniq⟩ := H1 (B.σ 0 (f.app _ e)) e (SSet.δ_comp_σ_succ_apply (S := B) 0 _).symm
  exact (uniq x ⟨hx, hx0⟩).trans (uniq _ ⟨NatTrans.naturality_apply f (SimplexCategory.σ 0).op e,
    SSet.δ_comp_σ_succ_apply (S := E) 0 _⟩).symm

include H1 H2 in
/-- Over a Kan complex, where edges and triangles lift from their initial vertex, an
edge also lifts to an edge with a prescribed final vertex. -/
theorem exists_lift_edge_of_target [KanComplex B] (g : B _⦋1⦌) (e : E _⦋0⦌)
    (he : f.app _ e = B.δ 0 g) : ∃ x : E _⦋1⦌, f.app _ x = g ∧ E.δ 0 x = e := by
  obtain ⟨s, hs0, hs1⟩ := exists_triangle_of_target_eq g (B.σ 0 (f.app _ e))
    (he.symm.trans (SSet.δ_comp_σ_self_apply (S := B) 0 _).symm)
  obtain ⟨τ, hτ, hτ0⟩ := H2 s e (by
    rw [δ_one_δ_two, hs1]; exact (SSet.δ_comp_σ_succ_apply (S := B) 0 _).symm)
  have hy : E.δ 1 τ = E.σ 0 e := eq_σ_of_app_eq_σ H1
    ((NatTrans.naturality_apply f (SimplexCategory.δ 1).op τ).trans (by rw [hτ]; exact hs1))
    ((δ_one_δ_two τ).symm.trans hτ0)
  refine ⟨E.δ 0 τ,
    (NatTrans.naturality_apply f (SimplexCategory.δ 0).op τ).trans (by rw [hτ]; exact hs0), ?_⟩
  rw [← δ_zero_δ_one, hy]
  exact SSet.δ_comp_σ_self_apply (S := E) 0 e

include H1 H2 in
/-- Over a Kan complex, where edges and triangles lift from their initial vertex, two
edges over one edge with one final vertex are equal. -/
theorem edge_eq_of_target_eq [KanComplex B] {x x' : E _⦋1⦌}
    (hf : f.app _ x = f.app _ x') (ht : E.δ 0 x = E.δ 0 x') : x = x' := by
  obtain ⟨s, hs2, hs1⟩ := exists_triangle_of_source_eq (f.app _ x)
    (B.σ 0 (B.δ 1 (f.app _ x))) (SSet.δ_comp_σ_succ_apply (S := B) 0 _).symm
  have key : ∀ z : E _⦋1⦌, f.app _ z = f.app _ x → ∀ k : E _⦋1⦌, f.app _ k = B.δ 0 s →
      E.δ 1 k = E.δ 0 z → E.δ 0 k = E.δ 1 z := by
    intro z hz k hk hk1
    have hz1 : f.app _ (E.δ 1 z) = B.δ 1 (f.app _ x) := by
      rw [← hz]; exact NatTrans.naturality_apply f (SimplexCategory.δ 1).op z
    obtain ⟨τ, hτ, hτ0⟩ := H2 s (E.δ 1 z) (by rw [hs2]; exact hz1)
    have h2 : E.δ 2 τ = z := by
      obtain ⟨_, _, uniq⟩ := H1 (f.app _ x) (E.δ 1 z) hz1
      exact (uniq _ ⟨(NatTrans.naturality_apply f (SimplexCategory.δ 2).op τ).trans
        (by rw [hτ]; exact hs2), hτ0⟩).trans (uniq z ⟨hz, rfl⟩).symm
    have h1 : E.δ 1 τ = E.σ 0 (E.δ 1 z) := eq_σ_of_app_eq_σ H1
      ((NatTrans.naturality_apply f (SimplexCategory.δ 1).op τ).trans
        (by rw [hτ, hz1]; exact hs1))
      ((δ_one_δ_two τ).symm.trans hτ0)
    have h0 : E.δ 0 τ = k := by
      obtain ⟨_, _, uniq⟩ := H1 (B.δ 0 s) (E.δ 0 z) (by
        rw [← δ_zero_δ_two, hs2, ← hz]
        exact NatTrans.naturality_apply f (SimplexCategory.δ 0).op z)
      exact (uniq (E.δ 0 τ) ⟨(NatTrans.naturality_apply f (SimplexCategory.δ 0).op τ).trans
        (by rw [hτ]; rfl), (δ_zero_δ_two τ).symm.trans (congrArg (fun t => E.δ 0 t) h2)⟩).trans
        (uniq k ⟨hk, hk1⟩).symm
    rw [← h0, ← δ_zero_δ_one, h1]
    exact SSet.δ_comp_σ_self_apply (S := E) 0 _
  have hx0 : f.app _ (E.δ 0 x) = B.δ 1 (B.δ 0 s) := by
    rw [← δ_zero_δ_two, hs2]; exact NatTrans.naturality_apply f (SimplexCategory.δ 0).op x
  obtain ⟨k, ⟨hk, hk1⟩, -⟩ := H1 (B.δ 0 s) (E.δ 0 x) hx0
  have hs : E.δ 1 x = E.δ 1 x' :=
    (key x rfl k hk hk1).symm.trans (key x' hf.symm k hk (hk1.trans ht))
  obtain ⟨_, _, uniq⟩ := H1 (f.app _ x) (E.δ 1 x)
    (NatTrans.naturality_apply f (SimplexCategory.δ 1).op x)
  exact (uniq x ⟨rfl, rfl⟩).trans (uniq x' ⟨hf.symm, hs.symm⟩).symm

end Lifting

end VertexLift

open VertexLift in
/-- Over a Kan complex `B`, `IsCovering` is the source's condition, which lifts a simplex from
its initial vertex only: lifting from the other vertices follows, since an edge of a Kan complex
is inverted by a triangle on either side.
Catalogue: qt-def-category-of-connected-coverings-of-a-classifying-space. -/
theorem isCovering_iff_initialVertex {E B : SSet.{u}} [KanComplex B] (f : E ⟶ B) :
    IsCovering f ↔ ∀ (n : ℕ) (b : B _⦋n⦌) (e : E _⦋0⦌),
      f.app _ e = B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op b →
      ∃! x : E _⦋n⦌, f.app _ x = b ∧ E.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x = e := by
  refine ⟨fun h n => h n _, fun H n i b e he => ?_⟩
  have H1 : ∀ (g : B _⦋1⦌) (e : E _⦋0⦌), f.app _ e = B.δ 1 g →
      ∃! x : E _⦋1⦌, f.app _ x = g ∧ E.δ 1 x = e := by
    intro g e he
    have := H 1 g e (he.trans (map_const_zero_one g).symm)
    simpa only [map_const_zero_one] using this
  have H2 : ∀ (s : B _⦋2⦌) (e : E _⦋0⦌), f.app _ e = B.δ 1 (B.δ 2 s) →
      ∃ τ : E _⦋2⦌, f.app _ τ = s ∧ E.δ 1 (E.δ 2 τ) = e := by
    intro s e he
    obtain ⟨τ, ⟨h1, h2⟩, -⟩ := H 2 s e (he.trans (map_const_zero_two s).symm)
    exact ⟨τ, h1, (map_const_zero_two τ).symm.trans h2⟩
  obtain ⟨j, rfl⟩ := SimplexCategory.exists_eq_const_of_zero i
  obtain ⟨x₁, hx₁, hx₁0⟩ := exists_lift_edge_of_target H1 H2
    (B.map (SimplexCategory.mkOfLe 0 j (Fin.zero_le j)).op b) e
    (he.trans (δ_zero_map_mkOfLe j b).symm)
  have hx₁1 : f.app _ (E.δ 1 x₁) =
      B.δ 1 (B.map (SimplexCategory.mkOfLe 0 j (Fin.zero_le j)).op b) := by
    rw [← hx₁]; exact NatTrans.naturality_apply f (SimplexCategory.δ 1).op x₁
  obtain ⟨τ, ⟨hτ, hτ0⟩, uniq⟩ := H n b (E.δ 1 x₁) (hx₁1.trans (δ_one_map_mkOfLe j b))
  have hedge : E.map (SimplexCategory.mkOfLe 0 j (Fin.zero_le j)).op τ = x₁ := by
    obtain ⟨_, _, uniq₁⟩ := H1 _ (E.δ 1 x₁) hx₁1
    exact (uniq₁ _ ⟨(NatTrans.naturality_apply f _ τ).trans (by rw [hτ]),
      (δ_one_map_mkOfLe j τ).trans hτ0⟩).trans (uniq₁ x₁ ⟨hx₁, rfl⟩).symm
  refine ⟨τ, ⟨hτ, ?_⟩, fun τ' ⟨hτ', hτ'j⟩ => ?_⟩
  · rw [← δ_zero_map_mkOfLe j τ, hedge, hx₁0]
  · have h' : E.map (SimplexCategory.mkOfLe 0 j (Fin.zero_le j)).op τ' = x₁ :=
      edge_eq_of_target_eq H1 H2
        ((NatTrans.naturality_apply f _ τ').trans (by rw [hτ', hx₁]))
        ((δ_zero_map_mkOfLe j τ').trans (hτ'j.trans hx₁0.symm))
    exact uniq τ' ⟨hτ', by rw [← δ_one_map_mkOfLe j τ', h']⟩

/-- For a Kan complex `T`, a connected covering is what the source calls one: a map `p : T₀ ⟶ T`
with `T₀` connected in which every simplex `σ` of `T` has exactly one lift `τ` from each vertex `x`
over its initial vertex.
Catalogue: qt-def-category-of-connected-coverings-of-a-classifying-space. -/
theorem isConnectedCovering_iff_initialVertex {T₀ T : SSet.{u}} [KanComplex T] (p : T₀ ⟶ T) :
    IsConnectedCovering p ↔ (∀ (n : ℕ) (σ : T _⦋n⦌) (x : T₀ _⦋0⦌),
      p.app _ x = T.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op σ →
      ∃! τ : T₀ _⦋n⦌, p.app _ τ = σ ∧ T₀.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op τ = x) ∧
      T₀.IsConnected :=
  and_congr_left' (isCovering_iff_initialVertex p)

/-- For a Kan complex `T`, the objects of `Cov(T)` are the maps over `T` that are connected
coverings in the source's sense (unique lifting from the initial vertex).
Catalogue: qt-def-category-of-connected-coverings-of-a-classifying-space. -/
theorem exists_connectedCoverings_obj_iff {T : SSet.{u}} [KanComplex T] (X : Over T) :
    (∃ Y : ConnectedCoverings T, Y.obj = X) ↔ (∀ (n : ℕ) (σ : T _⦋n⦌) (x : X.left _⦋0⦌),
      X.hom.app _ x = T.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op σ →
      ∃! τ : X.left _⦋n⦌, X.hom.app _ τ = σ ∧
        X.left.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op τ = x) ∧ X.left.IsConnected :=
  ⟨fun ⟨Y, hY⟩ => hY ▸ (isConnectedCovering_iff_initialVertex _).1 Y.property,
    fun h => ⟨⟨X, (isConnectedCovering_iff_initialVertex _).2 h⟩, rfl⟩⟩

/-- The morphisms of `Cov(T)` are the maps of total spaces over `T`, and they compose as maps of
simplicial sets.
Catalogue: qt-def-category-of-connected-coverings-of-a-classifying-space. -/
theorem connectedCoverings_hom_equiv {T : SSet.{u}} (X Y : ConnectedCoverings T) :
    ∃ e : (X ⟶ Y) ≃ {φ : X.obj.left ⟶ Y.obj.left // φ ≫ Y.obj.hom = X.obj.hom},
      (∀ f : X ⟶ Y, (e f : X.obj.left ⟶ Y.obj.left) = f.hom.left) ∧
      ∀ (Z : ConnectedCoverings T) (f : X ⟶ Y) (g : Y ⟶ Z),
        (f ≫ g).hom.left = f.hom.left ≫ g.hom.left :=
  ⟨{ toFun := fun f => ⟨f.hom.left, Over.w f.hom⟩
     invFun := fun φ => ObjectProperty.homMk (Over.homMk φ.1 φ.2)
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ => rfl, fun _ _ _ => rfl⟩

/-- The Kan hypothesis is used: the final vertex `Δ[0] ⟶ Δ[1]` lifts every simplex of `Δ[1]`
uniquely from its initial vertex (such a simplex is constant at `1`), yet it is not a covering:
the edge `0 → 1` ends at the image of the point and has no lift. -/
theorem initialVertex_not_isCovering_stdSimplex_δ_zero :
    (∀ (n : ℕ) (b : (Δ[1] : SSet.{u}) _⦋n⦌) (e : (Δ[0] : SSet.{u}) _⦋0⦌),
      (stdSimplex.δ (0 : Fin 2)).app _ e =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op b →
      ∃! x : (Δ[0] : SSet.{u}) _⦋n⦌, (stdSimplex.δ (0 : Fin 2)).app _ x = b ∧
        (Δ[0] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x = e) ∧
      ¬ IsCovering (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  have hval : ∀ (n : ℕ) (x : (Δ[0] : SSet.{u}) _⦋n⦌) (k : Fin (n + 1)),
      ((stdSimplex.δ (0 : Fin 2)).app _ x : (Δ[1] : SSet.{u}) _⦋n⦌) k = 1 := fun n x k => by
    show (SimplexCategory.δ (0 : Fin 2)).toOrderHom (x k) = 1
    generalize x k = y
    revert y; decide
  refine ⟨fun n b e he => ⟨stdSimplex.const 0 0 _, ⟨stdSimplex.ext _ _ fun k => ?_,
    Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩, fun h => ?_⟩
  · have h0 : b 0 = 1 := (congrArg (fun y : (Δ[1] : SSet.{u}) _⦋0⦌ => y 0) he).symm.trans
      (hval 0 e 0)
    have hk : b 0 ≤ b k := stdSimplex.monotone_apply b (Fin.zero_le k)
    rw [hval, h0] at *
    revert hk; generalize b k = y; revert y; decide
  · obtain ⟨x, ⟨hx, -⟩, -⟩ := h 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
      (stdSimplex.objEquiv.symm (𝟙 _)) (stdSimplex.const 0 0 _)
      (stdSimplex.ext _ _ fun k => by rw [hval]; rfl)
    have h10 : (1 : Fin 2) = 0 :=
      (hval 1 x 0).symm.trans (congrArg (fun y : (Δ[1] : SSet.{u}) _⦋1⦌ => y 0) hx)
    exact absurd h10 (by decide)

end SSet

end

end DeckInitialVertex
