import Canon.AlgebraicTopology.TQFT.TCFT.Basic

section

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.TCFTSanity

open ChainDGCategory DGSymmetricMonoidalCategory
open scoped TensorProduct

/-- Multiplication of `a + b ε`. -/
def dmul (x y : ℚ × ℚ) : ℚ × ℚ := (x.1 * y.1, x.1 * y.2 + x.2 * y.1)

/-- The degree-`n` part of `ℚ[ε]/ε²`: `ℚ` in degree `0`, `ℚ ε` in degree `1`. -/
def deg (n : ℤ) : Submodule ℚ (ℚ × ℚ) where
  carrier := {x | (n ≠ 0 → x.1 = 0) ∧ (n ≠ 1 → x.2 = 0)}
  add_mem' := by
    rintro a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
    exact ⟨fun h => by simp [ha0 h, hb0 h], fun h => by simp [ha1 h, hb1 h]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' := by
    rintro r a ⟨h0, h1⟩
    exact ⟨fun h => by simp [h0 h], fun h => by simp [h1 h]⟩

theorem mem_deg {n : ℤ} {x : ℚ × ℚ} : x ∈ deg n ↔ (n ≠ 0 → x.1 = 0) ∧ (n ≠ 1 → x.2 = 0) :=
  Iff.rfl

theorem deg_cases {n : ℤ} {x : ℚ × ℚ} (h : x ∈ deg n) :
    (n = 0 ∧ x.2 = 0) ∨ (n = 1 ∧ x.1 = 0) ∨ x = 0 := by
  obtain ⟨h0, h1⟩ := mem_deg.1 h
  by_cases hn0 : n = 0
  · exact Or.inl ⟨hn0, h1 (by omega)⟩
  · by_cases hn1 : n = 1
    · exact Or.inr (Or.inl ⟨hn1, h0 hn0⟩)
    · exact Or.inr (Or.inr (Prod.ext (h0 hn0) (h1 hn1)))

/-- Projection to degree `0`. -/
def proj0 : ℚ × ℚ →ₗ[ℚ] deg 0 :=
  LinearMap.codRestrict (deg 0) (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ)
    (fun _ => ⟨fun h => absurd rfl h, fun _ => rfl⟩)

/-- Projection to degree `1`. -/
def proj1 : ℚ × ℚ →ₗ[ℚ] deg 1 :=
  LinearMap.codRestrict (deg 1) (LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ)
    (fun _ => ⟨fun _ => rfl, fun h => absurd rfl h⟩)

/-- `a + b ε ↦ (a, b ε)`. -/
def decomposeHom : ℚ × ℚ →+ DirectSum ℤ (fun n => ↥(deg n)) :=
  (DirectSum.of (fun n => ↥(deg n)) 0).comp proj0.toAddMonoidHom +
    (DirectSum.of (fun n => ↥(deg n)) 1).comp proj1.toAddMonoidHom

/-- The grading of `ℚ[ε]/ε²` is a decomposition. -/
@[instance_reducible]
def decomp : DirectSum.Decomposition deg :=
  DirectSum.Decomposition.ofAddHom _ decomposeHom
    (AddMonoidHom.ext fun x => by
      simp [decomposeHom]
      show ((x.1, 0) : ℚ × ℚ) + (0, x.2) = x
      simp)
    (DirectSum.addHom_ext fun i y => by
      obtain ⟨y, hy⟩ := y
      rcases deg_cases hy with ⟨rfl, h2⟩ | ⟨rfl, h1⟩ | rfl
      · have a : proj0 y = ⟨y, hy⟩ := Subtype.ext (Prod.ext rfl h2.symm)
        have b : proj1 y = 0 := Subtype.ext (Prod.ext rfl h2)
        simp [decomposeHom, a, b]
      · have a : proj0 y = 0 := Subtype.ext (Prod.ext h1 rfl)
        have b : proj1 y = ⟨y, hy⟩ := Subtype.ext (Prod.ext h1.symm rfl)
        simp [decomposeHom, a, b]
      · simp
        exact (map_zero (DirectSum.of (fun i => ↥(deg i)) i)).symm)

/-- The differential `a + b ε ↦ c b`. -/
def dd (c : ℚ) : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ where
  toFun x := (c * x.2, 0)
  map_add' a b := Prod.ext (by simp [mul_add]) (by simp)
  map_smul' r a := Prod.ext (by simp; ring) (by simp)

@[simp] theorem dd_apply (c : ℚ) (x : ℚ × ℚ) : dd c x = (c * x.2, 0) := rfl

theorem dmul_one_left (x : ℚ × ℚ) : dmul (1, 0) x = x :=
  Prod.ext (by simp [dmul]) (by simp [dmul])

theorem dmul_one_right (x : ℚ × ℚ) : dmul x (1, 0) = x :=
  Prod.ext (by simp [dmul]) (by simp [dmul])

theorem dmul_assoc (x y z : ℚ × ℚ) : dmul (dmul x y) z = dmul x (dmul y z) :=
  Prod.ext (by simp only [dmul]; ring) (by simp only [dmul]; ring)

theorem dmul_add_left (x x' y : ℚ × ℚ) : dmul (x + x') y = dmul x y + dmul x' y :=
  Prod.ext (by simp only [dmul, Prod.fst_add, Prod.snd_add]; ring)
    (by simp only [dmul, Prod.fst_add, Prod.snd_add]; ring)

theorem dmul_add_right (x y y' : ℚ × ℚ) : dmul x (y + y') = dmul x y + dmul x y' :=
  Prod.ext (by simp only [dmul, Prod.fst_add, Prod.snd_add]; ring)
    (by simp only [dmul, Prod.fst_add, Prod.snd_add]; ring)

theorem dmul_smul_left (r : ℚ) (x y : ℚ × ℚ) : dmul (r • x) y = r • dmul x y :=
  Prod.ext (by simp only [dmul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (by simp only [dmul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

theorem dmul_smul_right (r : ℚ) (x y : ℚ × ℚ) : dmul x (r • y) = r • dmul x y :=
  Prod.ext (by simp only [dmul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (by simp only [dmul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

theorem dd_dd (c : ℚ) (x : ℚ × ℚ) : dd c (dd c x) = 0 := Prod.ext (by simp) (by simp)

theorem dd_mem (c : ℚ) {n : ℤ} {x : ℚ × ℚ} (hx : x ∈ deg n) : dd c x ∈ deg (n - 1) :=
  mem_deg.2 ⟨fun h => by simp [(mem_deg.1 hx).2 (by omega)], fun _ => rfl⟩

theorem dmul_mem {p q : ℤ} {x y : ℚ × ℚ} (hx : x ∈ deg p) (hy : y ∈ deg q) :
    dmul x y ∈ deg (p + q) := by
  obtain ⟨hx1, hx2⟩ := mem_deg.1 hx
  obtain ⟨hy1, hy2⟩ := mem_deg.1 hy
  refine mem_deg.2 ⟨fun h => ?_, fun h => ?_⟩ <;> simp only [dmul]
  · by_cases hp : p = 0
    · rw [hy1 (by omega), mul_zero]
    · rw [hx1 hp, zero_mul]
  · by_cases hp : p = 0
    · rw [hx2 (by omega), hy2 (by omega)]; ring
    · rw [hx1 hp]
      by_cases hp1 : p = 1
      · rw [hy1 (by omega)]; ring
      · rw [hx2 hp1]; ring

theorem leibniz_right (c : ℚ) {q : ℤ} (x : ℚ × ℚ) {y : ℚ × ℚ} (hy : y ∈ deg q) :
    dd c (dmul x y) = dmul x (dd c y) + q.negOnePow • dmul (dd c x) y := by
  rcases deg_cases hy with ⟨rfl, h2⟩ | ⟨rfl, h1⟩ | rfl <;>
    refine Prod.ext ?_ ?_ <;> simp [dmul, *] <;> ring

theorem leibniz_left (c : ℚ) {p : ℤ} {x : ℚ × ℚ} (y : ℚ × ℚ) (hx : x ∈ deg p) :
    dd c (dmul x y) = dmul (dd c x) y + p.negOnePow • dmul x (dd c y) := by
  rcases deg_cases hx with ⟨rfl, h2⟩ | ⟨rfl, h1⟩ | rfl <;>
    refine Prod.ext ?_ ?_ <;> simp [dmul, *] <;> ring

theorem interchange {p q : ℤ} {x : ℚ × ℚ} (x' y : ℚ × ℚ) {y' : ℚ × ℚ} (hx : x ∈ deg p)
    (hy' : y' ∈ deg q) :
    dmul (dmul x y) (dmul x' y') = (p * q).negOnePow • dmul (dmul x x') (dmul y y') := by
  rcases deg_cases hx with ⟨rfl, hx2⟩ | ⟨rfl, hx1⟩ | rfl <;>
  rcases deg_cases hy' with ⟨rfl, hy2⟩ | ⟨rfl, hy1⟩ | rfl <;>
    refine Prod.ext ?_ ?_ <;> simp [dmul, *] <;> ring

theorem comm_sign {p q : ℤ} {x y : ℚ × ℚ} (hx : x ∈ deg p) (hy : y ∈ deg q) :
    dmul (dmul x y) (1, 0) = (p * q).negOnePow • dmul (1, 0) (dmul y x) := by
  rcases deg_cases hx with ⟨rfl, hx2⟩ | ⟨rfl, hx1⟩ | rfl <;>
  rcases deg_cases hy with ⟨rfl, hy2⟩ | ⟨rfl, hy1⟩ | rfl <;>
    refine Prod.ext ?_ ?_ <;> simp [dmul, *] <;> ring

/-- One object; endomorphisms `ℚ[ε]/ε²`. -/
inductive DualObj (c : ℚ) : Type
  | star

namespace DualObj

variable (c : ℚ)

instance : Category (DualObj c) where
  Hom _ _ := ℚ × ℚ
  id _ := (1, 0)
  comp f g := dmul f g
  id_comp f := dmul_one_left f
  comp_id f := dmul_one_right f
  assoc f g h := dmul_assoc f g h

@[simp] theorem comp_def {X Y Z : DualObj c} (f : X ⟶ Y) (g : Y ⟶ Z) : f ≫ g = dmul f g := rfl

@[simp] theorem id_def (X : DualObj c) : 𝟙 X = ((1 : ℚ), (0 : ℚ)) := rfl

instance : Preadditive (DualObj c) where
  homGroup _ _ := inferInstanceAs (AddCommGroup (ℚ × ℚ))
  add_comp _ _ _ f f' g := dmul_add_left f f' g
  comp_add _ _ _ f g g' := dmul_add_right f g g'

instance : Linear ℚ (DualObj c) where
  homModule _ _ := inferInstanceAs (Module ℚ (ℚ × ℚ))
  smul_comp _ _ _ r f g := dmul_smul_left r f g
  comp_smul _ _ _ f r g := dmul_smul_right r f g

instance : ChainDGCategory ℚ (DualObj c) where
  homDeg _ _ := deg
  decomposition _ _ := decomp
  d _ _ := dd c
  d_mem hx := dd_mem c hx
  d_d x := dd_dd c x
  id_mem _ := mem_deg.2 ⟨fun h => absurd rfl h, fun _ => rfl⟩
  comp_mem hf hg := dmul_mem hf hg
  d_comp f _ hg := leibniz_right c f hg

@[simp] theorem d_eq (X Y : DualObj c) (x : X ⟶ Y) : d X Y x = (c * x.2, 0) := rfl

instance : DGSymmetricMonoidalCategory ℚ (DualObj c) where
  tensorObj _ _ := .star
  tensorHom := Linear.comp (S := ℚ) (DualObj.star : DualObj c) .star .star
  tensorHom_mem hf hg := dmul_mem hf hg
  d_tensorHom g hf := leibniz_left c g hf
  tensorHom_id _ _ := Prod.ext (by simp [dmul]) (by simp [dmul])
  tensorHom_comp f' g := fun hf hg' => interchange f' g hf hg'
  associator _ _ _ := Iso.refl _
  associator_mem _ _ _ := (closedDegZero (DualObj c)).id_mem _
  associator_naturality f g h := Prod.ext (by simp [dmul]; ring) (by simp [dmul]; ring)
  braiding _ _ := Iso.refl _
  braiding_mem _ _ := (closedDegZero (DualObj c)).id_mem _
  braiding_naturality hf hg := comm_sign hf hg
  pentagon _ _ _ _ := Prod.ext (by simp [dmul]) (by simp [dmul])
  hexagon _ _ _ := Prod.ext (by simp [dmul]) (by simp [dmul])
  symmetry _ _ := Prod.ext (by simp [dmul]) (by simp [dmul])

/-- `ε`, closed iff `c = 0`, of degree `1`. -/
def eps : (DualObj.star : DualObj c) ⟶ .star := ((0 : ℚ), (1 : ℚ))

/-- The object of `Z₀`. -/
abbrev S : ZeroCycleCategory (DualObj c) := ⟨.star⟩

/-- The zero map of `Z₀`. -/
def zeroZ : S c ⟶ S c := ⟨0, ⟨Submodule.zero_mem _, map_zero _⟩⟩

/-- The object of the closed-morphism category. -/
abbrev T : WideSubcategory (closed (DualObj c)) := ⟨.star⟩

/-- The zero map of the closed-morphism category. -/
def zeroC : T c ⟶ T c := ⟨0, map_zero _⟩

end DualObj

open DualObj

/-- For `d = 0`, homologous means equal. -/
theorem homologous_iff_eq_of_d_zero {X Y : DualObj 0} (f g : X ⟶ Y) :
    Homologous f g ↔ f = g := by
  constructor
  · rintro ⟨h, e⟩
    have : (0 : X ⟶ Y) = f - g := by rw [← e]; exact Prod.ext (by simp) (by simp)
    exact sub_eq_zero.1 this.symm
  · rintro rfl
    exact ⟨0, by rw [map_zero, sub_self]⟩

/-- Equal maps are homologous. -/
theorem homologous_of_eq {R : Type w} [CommRing R] {B : Type u₂} [Category.{v₂} B] [Preadditive B]
    [Linear R B] [ChainDGCategory R B] {X Y : B} {f g : X ⟶ Y} (h : f = g) : Homologous f g :=
  ⟨0, by rw [map_zero, h, sub_self]⟩

/-- Every boundary is homologous to zero, whatever its degree. -/
theorem homologous_d_zero {R : Type w} [CommRing R] {B : Type u₂} [Category.{v₂} B] [Preadditive B]
    [Linear R B] [ChainDGCategory R B] {X Y : B} (h : X ⟶ Y) : Homologous (d X Y h) 0 :=
  ⟨h, (sub_zero _).symm⟩

/-- Every closed degree-`0` map of the acyclic `ℚ[ε]/ε²` (`d ε = 1`) is a quasi-isomorphism. -/
theorem quasiIso_acyclic {X Y : ZeroCycleCategory (DualObj 1)} (f : X ⟶ Y) :
    quasiIso (DualObj 1) f := by
  obtain ⟨⟨⟩⟩ := X
  obtain ⟨⟨⟩⟩ := Y
  have h2 : (f.hom : ℚ × ℚ).2 = 0 := (mem_deg.1 f.property.1).2 (by decide)
  have e : (Quotient.functor (zeroBoundaryRel (DualObj 1))).map f =
      (Quotient.functor (zeroBoundaryRel (DualObj 1))).map (𝟙 _) :=
    Quotient.sound _ ⟨((0 : ℚ), (f.hom : ℚ × ℚ).1 - 1),
      mem_deg.2 ⟨fun _ ↦ rfl, fun h ↦ absurd rfl h⟩,
      Prod.ext (by simp; rfl)
        (by show (0 : ℚ) = (f.hom : ℚ × ℚ).2 - (0 : ℚ); rw [h2, sub_zero])⟩
  show IsIso ((Quotient.functor _).map f)
  rw [e, Functor.map_id]
  infer_instance

/-- The identity of `ℚ[ε]/ε²` with `μ = a · 𝟙`. -/
def scaleDGSM (c a : ℚ) : DGSymmetricMonoidalFunctor ℚ (DualObj c) (DualObj c) where
  toFunctor := 𝟭 _
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_mem h := h
  map_d _ := rfl
  μ _ _ := ((a : ℚ), (0 : ℚ))
  μ_mem _ _ := ⟨mem_deg.2 ⟨fun h ↦ absurd rfl h, fun _ ↦ rfl⟩, Prod.ext (by simp) rfl⟩
  μ_natural f g := by
    change dmul (dmul f g) (a, 0) = dmul (a, 0) (dmul f g)
    exact Prod.ext (by simp [dmul]; ring) (by simp [dmul]; ring)
  associativity _ _ _ := by
    change dmul (dmul (a, 0) (1, 0)) (dmul (a, 0) (1, 0)) =
      dmul (1, 0) (dmul (dmul (1, 0) (a, 0)) (a, 0))
    exact Prod.ext (by simp [dmul]) (by simp [dmul])
  symmetry _ _ := by
    change dmul (1, 0) (a, 0) = dmul (a, 0) (1, 0)
    exact Prod.ext (by simp [dmul]) (by simp [dmul])

section Generic

variable {R : Type w} [CommRing R]
  {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear R A] [ChainDGCategory R A]
  [DGSymmetricMonoidalCategory R A]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear R B] [ChainDGCategory R B]
  [DGSymmetricMonoidalCategory R B]

/-- The identity morphism `F → F` of `A`-modules. -/
def idHom (F : DGSymmetricMonoidalFunctor R A B) : DGSymmetricMonoidalNatTrans F F where
  app X := 𝟙 (F.obj X)
  app_mem _ := (closedDegZero B).id_mem _
  naturality g := by simp
  app_μ X Y := by
    rw [tensorHom_id]
    simp

/-- The identity morphism `F → id^*F` of `A`-modules. -/
def idCompHom (F : DGSymmetricMonoidalFunctor R A B) :
    DGSymmetricMonoidalNatTrans F ((DGSymmetricMonoidalFunctor.id R A).comp F) where
  app X := 𝟙 (F.obj X)
  app_mem _ := (closedDegZero B).id_mem _
  naturality g := by
    show F.map g ≫ 𝟙 _ = 𝟙 _ ≫ F.map g
    simp
  app_μ X Y := by
    show F.μ X Y ≫ 𝟙 _ = tensorHom (𝟙 (F.obj X)) (𝟙 (F.obj Y)) ≫ F.μ X Y ≫ F.map (𝟙 _)
    rw [tensorHom_id, Functor.map_id]
    simp

/-- The identity symmetric monoidal functor is h-split (`μ = 𝟙`).
Catalogue: qt-def-closed-topological-conformal-field-theory. -/
theorem isHSplit_id : (DGSymmetricMonoidalFunctor.id R A).IsHSplit := fun X Y => by
  show IsIso ((Quotient.functor _).map (𝟙 (⟨tensorObj X Y⟩ : ZeroCycleCategory A)))
  rw [Functor.map_id]
  infer_instance

end Generic

section Boundary

open OpenClosedBoundary

/-- Every purely open object with two open boundaries is `{s₀, t₀} ⊔ {s₁, t₁}`, in this order.
Catalogue: qt-def-the-single-open-boundary-object-1-2-of-o-d. -/
theorem eq_union_interval_of_numOpen_eq_two {Λ : Type} (α : OpenClosedBoundary Λ)
    (h0 : α.numClosed = 0) (h2 : α.numOpen = 2) :
    α = (interval (α.src ⟨0, by omega⟩) (α.tgt ⟨0, by omega⟩)).union
      (interval (α.src ⟨1, by omega⟩) (α.tgt ⟨1, by omega⟩)) := by
  obtain ⟨c, o, s, t⟩ := α
  change c = 0 at h0
  change o = 2 at h2
  subst h0 h2
  show (⟨0, 2, s, t⟩ : OpenClosedBoundary Λ) =
    ⟨0, 2, Fin.append (m := 1) (n := 1) (fun _ => s ⟨0, by omega⟩) (fun _ => s ⟨1, by omega⟩),
      Fin.append (m := 1) (n := 1) (fun _ => t ⟨0, by omega⟩) (fun _ => t ⟨1, by omega⟩)⟩
  congr 1 <;> funext i <;> fin_cases i <;> rfl

/-- `{λ₁, λ₂}` is an object of `O^d_Λ` (no closed part) and not of `C^d` (it has an open part).
Catalogue: qt-def-the-single-open-boundary-object-1-2-of-o-d. -/
theorem interval_numClosed_eq_zero_numOpen_ne_zero {Λ : Type} (a b : Λ) :
    (interval a b).numClosed = 0 ∧ (interval a b).numOpen ≠ 0 :=
  ⟨rfl, fun h => one_ne_zero h⟩

/-- The empty boundary. -/
def emptyB (Λ : Type) : OpenClosedBoundary Λ := ⟨0, 0, Fin.elim0, Fin.elim0⟩

theorem union_emptyB (Λ : Type) : (emptyB Λ).union (emptyB Λ) = emptyB Λ := by
  show (⟨0, 0, Fin.append (m := 0) (n := 0) Fin.elim0 Fin.elim0,
    Fin.append (m := 0) (n := 0) Fin.elim0 Fin.elim0⟩ : OpenClosedBoundary Λ) = ⟨0, 0, _, _⟩
  congr 1 <;> funext i <;> exact i.elim0

/-- Degenerate case: the empty boundary (`numOpen = 0`, no labels) is a two-sided unit of `⊔`.
Catalogue: qt-def-the-single-open-boundary-object-1-2-of-o-d. -/
theorem emptyB_union_and_union_emptyB {Λ : Type} (α : OpenClosedBoundary Λ) :
    (emptyB Λ).union α = α ∧ α.union (emptyB Λ) = α := by
  obtain ⟨c, o, s, t⟩ := α
  refine ⟨?_, ?_⟩
  · show (⟨0 + c, 0 + o, Fin.append (m := 0) Fin.elim0 s, Fin.append (m := 0) Fin.elim0 t⟩ :
      OpenClosedBoundary Λ) = ⟨c, o, s, t⟩
    rw [OpenClosedBoundary.mk.injEq, Fin.append_left_nil _ _ rfl, Fin.append_left_nil _ _ rfl]
    refine ⟨Nat.zero_add c, Nat.zero_add o, ?_, ?_⟩ <;>
      exact (Fin.heq_fun_iff (Nat.zero_add o)).2 fun _ => rfl
  · show (⟨c + 0, o + 0, Fin.append (n := 0) s Fin.elim0, Fin.append (n := 0) t Fin.elim0⟩ :
      OpenClosedBoundary Λ) = ⟨c, o, s, t⟩
    rw [Fin.append_right_nil _ _ rfl, Fin.append_right_nil _ _ rfl]
    rfl

end Boundary

/-- The identity closed TCFT of `ℚ[ε]/ε²` (`d = 0`). -/
def idTCFT : ClosedTCFT ℚ (DualObj 0) (DualObj 0) := ⟨.id ℚ _, isHSplit_id⟩

/-- h-split, not split: into the acyclic `ℚ[ε]/ε²` (`d ε = 1`), `μ = 0` is a closed TCFT.
Catalogue: qt-def-closed-topological-conformal-field-theory. -/
theorem exists_closedTCFT_μ_eq_zero_acyclic :
    ∃ Φ : ClosedTCFT ℚ (DualObj 1) (DualObj 1), Φ.μ .star .star = 0 :=
  ⟨⟨scaleDGSM 1 0, fun _ _ => quasiIso_acyclic _⟩, rfl⟩

/-- `a · 𝟙` as an endomorphism of the identity closed TCFT, for `a² = a`. -/
def scalarHom (a : ℚ) (ha : a = 0 ∨ a = 1) : ClosedTCFT.Hom idTCFT idTCFT where
  app _ := ((a : ℚ), (0 : ℚ))
  app_mem _ := ⟨mem_deg.2 ⟨fun h ↦ absurd rfl h, fun _ ↦ rfl⟩, Prod.ext (by simp) rfl⟩
  naturality g := by
    change dmul g (a, 0) = dmul (a, 0) g
    exact Prod.ext (by simp [dmul]; ring) (by simp [dmul]; ring)
  app_μ _ _ := by
    change dmul (1, 0) (a, 0) = dmul (dmul (a, 0) (a, 0)) (1, 0)
    rcases ha with rfl | rfl <;> exact Prod.ext (by simp [dmul]) (by simp [dmul])

/-- Morphisms respect `μ`: `a · 𝟙` is an endomorphism of the identity closed TCFT iff `a² = a`.
Catalogue: qt-def-closed-topological-conformal-field-theory. -/
theorem exists_hom_scalar_iff (a : ℚ) :
    (∃ η : ClosedTCFT.Hom idTCFT idTCFT, ∀ X, η.app X = ((a : ℚ), (0 : ℚ))) ↔ a = 0 ∨ a = 1 := by
  constructor
  · rintro ⟨η, hη⟩
    have e := η.app_μ .star .star
    simp only [hη] at e
    change dmul (1, 0) (a, 0) = dmul (dmul (a, 0) (a, 0)) (1, 0) at e
    have e2 : a = a * a := by
      have := congrArg _root_.Prod.fst e
      simp only [dmul] at this
      linarith
    have : a * (a - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · exact fun ha => ⟨scalarHom a ha, fun _ => rfl⟩

/-- The constant family. -/
abbrev fam (c : ℚ) : Type → Type := fun _ => DualObj c

/-- The induced functors: identities. -/
def indId : ∀ {Λ Λ' : Type}, (Λ → Λ') → DGSymmetricMonoidalFunctor ℚ (fam 0 Λ) (fam 0 Λ') :=
  fun _ => .id ℚ (DualObj 0)

/-- The open TCFT `(Λ, id)`. -/
def openId (Λ : Type) : OpenTCFT ℚ (DualObj 0) (fam 0) := ⟨Λ, .id ℚ (DualObj 0), isHSplit_id⟩

/-- Morphisms change the D-branes along a map: `(∅, id) → (pt, id)` exists.
Catalogue: qt-def-open-topological-conformal-field-theory. -/
theorem nonempty_openTCFT_hom_empty_unit :
    Nonempty (OpenTCFT.Hom indId (openId PEmpty) (openId PUnit)) :=
  ⟨⟨PEmpty.elim, idCompHom (.id ℚ (DualObj 0))⟩⟩

/-- Non-instance: there is no morphism `(pt, id) → (∅, id)`, since there is no map `pt → ∅`.
Catalogue: qt-def-open-topological-conformal-field-theory. -/
theorem isEmpty_openTCFT_hom_unit_empty :
    IsEmpty (OpenTCFT.Hom indId (openId PUnit) (openId PEmpty)) :=
  ⟨fun h => (h.toFun PUnit.unit).elim⟩

/-- The open-closed TCFT `(Λ, id)`. -/
def openClosedId (Λ : Type) : OpenClosedTCFT ℚ (DualObj 0) (fam 0) :=
  ⟨Λ, .id ℚ (DualObj 0), isHSplit_id⟩

/-- Morphisms change the D-branes along a map: `(∅, id) → (pt, id)` exists.
Catalogue: qt-def-open-closed-topological-conformal-field-theory. -/
theorem nonempty_openClosedTCFT_hom_empty_unit :
    Nonempty (OpenClosedTCFT.Hom indId (openClosedId PEmpty) (openClosedId PUnit)) :=
  ⟨⟨PEmpty.elim, idCompHom (.id ℚ (DualObj 0))⟩⟩

/-- Non-instance: there is no morphism `(pt, id) → (∅, id)`.
Catalogue: qt-def-open-closed-topological-conformal-field-theory. -/
theorem isEmpty_openClosedTCFT_hom_unit_empty :
    IsEmpty (OpenClosedTCFT.Hom indId (openClosedId PUnit) (openClosedId PEmpty)) :=
  ⟨fun h => (h.toFun PUnit.unit).elim⟩

/-- Degenerate case: the identities of a one-object category whose object is the empty boundary
(both purely open and purely closed) are inclusions `i`, `j`.
Catalogue: qt-con-natural-inclusion-functors-of-open-and-closed-moduli-categor. -/
theorem nonempty_openClosedInclusions_id (Λ : Type) :
    Nonempty (OpenClosedInclusions ℚ Λ (DualObj 0) (DualObj 0) (DualObj 0)) :=
  ⟨{ boundary := fun _ => emptyB Λ
     boundary_tensorObj := fun _ _ => (union_emptyB Λ).symm
     i := .id ℚ _
     j := .id ℚ _
     i_μ := fun _ _ => ⟨rfl, (eqToHom_refl _ _).symm⟩
     j_μ := fun _ _ => ⟨rfl, (eqToHom_refl _ _).symm⟩
     i_injective := fun _ _ h => h
     j_injective := fun _ _ h => h
     range_i := Set.ext fun x => ⟨fun _ => rfl, fun _ => ⟨x, rfl⟩⟩
     range_j := Set.ext fun x => ⟨fun _ => rfl, fun _ => ⟨x, rfl⟩⟩
     i_map_bijective := fun _ _ => ⟨fun _ _ h => h, fun f => ⟨f, rfl⟩⟩
     j_map_injective := fun _ _ _ _ h => h }⟩

/-- Non-instance: `i` is faithful, so the dgsm functor `ℚ[ε]/ε² → ℚ[ε]/ε²`, `ε ↦ 0` (`d = 0`)
is not an inclusion `i`.
Catalogue: qt-con-natural-inclusion-functors-of-open-and-closed-moduli-categor. -/
theorem not_exists_openClosedInclusions_proj (Λ : Type) :
    ¬ ∃ I : OpenClosedInclusions ℚ Λ (DualObj 0) (DualObj 0) (DualObj 0),
      ∀ f : (DualObj.star : DualObj 0) ⟶ .star, (I.i.map f : ℚ × ℚ) = (f.1, 0) := by
  rintro ⟨I, hI⟩
  have h := (I.i_map_bijective .star .star).1
    (show I.i.map (eps 0) = I.i.map (0 : (DualObj.star : DualObj 0) ⟶ .star) by
      rw [hI, hI]; rfl)
  have := congrArg _root_.Prod.snd h
  simp [eps] at this

/-- A set of objects with a product, for the dg category in which every complex of morphisms is
`ℚ[ε]/ε²` with `d = 0`. -/
structure DualOn (X : Type) (t : X → X → X) where
  val : X

namespace DualOn

variable {X Y : Type} {t : X → X → X} {t' : Y → Y → Y}

instance : Category (DualOn X t) where
  Hom _ _ := ℚ × ℚ
  id _ := (1, 0)
  comp f g := dmul f g
  id_comp f := dmul_one_left f
  comp_id f := dmul_one_right f
  assoc f g h := dmul_assoc f g h

instance : Preadditive (DualOn X t) where
  homGroup _ _ := inferInstanceAs (AddCommGroup (ℚ × ℚ))
  add_comp _ _ _ f f' g := dmul_add_left f f' g
  comp_add _ _ _ f g g' := dmul_add_right f g g'

instance : Linear ℚ (DualOn X t) where
  homModule _ _ := inferInstanceAs (Module ℚ (ℚ × ℚ))
  smul_comp _ _ _ r f g := dmul_smul_left r f g
  comp_smul _ _ _ f r g := dmul_smul_right r f g

instance : ChainDGCategory ℚ (DualOn X t) where
  homDeg _ _ := deg
  decomposition _ _ := decomp
  d _ _ := dd 0
  d_mem hx := dd_mem 0 hx
  d_d x := dd_dd 0 x
  id_mem _ := mem_deg.2 ⟨fun h => absurd rfl h, fun _ => rfl⟩
  comp_mem hf hg := dmul_mem hf hg
  d_comp f _ hg := leibniz_right 0 f hg

/-- Any two objects are isomorphic by the unit `1`. -/
def isoOne (P Q : DualOn X t) : P ≅ Q where
  hom := ((1 : ℚ), (0 : ℚ))
  inv := ((1 : ℚ), (0 : ℚ))
  hom_inv_id := dmul_one_left (1, 0)
  inv_hom_id := dmul_one_left (1, 0)

theorem isoOne_mem (P Q : DualOn X t) : closedDegZero (DualOn X t) (isoOne P Q).hom :=
  ⟨mem_deg.2 ⟨fun h => absurd rfl h, fun _ => rfl⟩, Prod.ext (mul_zero 0) rfl⟩

instance : DGSymmetricMonoidalCategory ℚ (DualOn X t) where
  tensorObj P Q := ⟨t P.val Q.val⟩
  tensorHom := Linear.comp (S := ℚ) (DualObj.star : DualObj 0) .star .star
  tensorHom_mem hf hg := dmul_mem hf hg
  d_tensorHom g hf := leibniz_left 0 g hf
  tensorHom_id _ _ := dmul_one_left (1, 0)
  tensorHom_comp f' g := fun hf hg' => interchange f' g hf hg'
  associator _ _ _ := isoOne _ _
  associator_mem _ _ _ := isoOne_mem _ _
  associator_naturality f g h := (dmul_one_right _).trans
    ((dmul_assoc f g h).trans (dmul_one_left _).symm)
  braiding _ _ := isoOne _ _
  braiding_mem _ _ := isoOne_mem _ _
  braiding_naturality hf hg := comm_sign hf hg
  pentagon _ _ _ _ := by
    change dmul (dmul (1, 0) (1, 0)) (dmul (1, 0) (dmul (1, 0) (1, 0))) = dmul (1, 0) (1, 0)
    simp only [dmul_one_left]
  hexagon _ _ _ := by
    change dmul (1, 0) (dmul (1, 0) (1, 0)) =
      dmul (dmul (1, 0) (1, 0)) (dmul (1, 0) (dmul (1, 0) (1, 0)))
    simp only [dmul_one_left]
  symmetry _ _ := dmul_one_left (1, 0)

/-- A map of objects as a functor that does not change morphisms. -/
def along (φ : X → Y) : DGSymmetricMonoidalFunctor ℚ (DualOn X t) (DualOn Y t') where
  obj P := ⟨φ P.val⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_mem h := h
  map_d _ := rfl
  μ _ _ := (isoOne _ _).hom
  μ_mem _ _ := isoOne_mem _ _
  μ_natural f g := (dmul_one_right _).trans (dmul_one_left _).symm
  associativity _ _ _ := by
    change dmul (dmul (1, 0) (1, 0)) (dmul (1, 0) (1, 0)) =
      dmul (1, 0) (dmul (dmul (1, 0) (1, 0)) (1, 0))
    simp only [dmul_one_left]
  symmetry _ _ := rfl

end DualOn

/-- The boundary types with branes in `Λ`. -/
abbrev AllTypes (Λ : Type) := DualOn (OpenClosedBoundary Λ) .union

/-- The boundary types without circles. -/
abbrev OpenTypes (Λ : Type) := DualOn {α : OpenClosedBoundary Λ // α.numClosed = 0}
  fun α β => ⟨α.1.union β.1, by
    change α.1.numClosed + β.1.numClosed = 0
    rw [α.2, β.2]⟩

/-- The boundary types without intervals. -/
abbrev ClosedTypes (Λ : Type) := DualOn {α : OpenClosedBoundary Λ // α.numOpen = 0}
  fun α β => ⟨α.1.union β.1, by
    change α.1.numOpen + β.1.numOpen = 0
    rw [α.2, β.2]⟩

/-- The boundary types without circles and those without intervals among all boundary types.
Catalogue: qt-con-natural-inclusion-functors-of-open-and-closed-moduli-categor. -/
def typeInclusions (Λ : Type) :
    BoundaryTypeInclusions ℚ Λ (OpenTypes Λ) (ClosedTypes Λ) (AllTypes Λ) where
  boundary := DualOn.val
  boundary_tensorObj _ _ := rfl
  i := DualOn.along Subtype.val
  j := DualOn.along Subtype.val
  i_μ _ _ := ⟨rfl, rfl⟩
  j_μ _ _ := ⟨rfl, rfl⟩
  i_injective P Q h := congrArg DualOn.mk (Subtype.ext (congrArg DualOn.val h))
  j_injective P Q h := congrArg DualOn.mk (Subtype.ext (congrArg DualOn.val h))
  range_i := Set.ext fun P => ⟨by rintro ⟨Q, rfl⟩; exact Q.val.2, fun h => ⟨⟨⟨P.val, h⟩⟩, rfl⟩⟩
  range_j := Set.ext fun P => ⟨by rintro ⟨Q, rfl⟩; exact Q.val.2, fun h => ⟨⟨⟨P.val, h⟩⟩, rfl⟩⟩
  i_map_bijective _ _ := Function.bijective_id
  j_map_injective _ _ := Function.injective_id
  boundary_bijective := ⟨fun _ _ h => congrArg DualOn.mk h, fun α => ⟨⟨α⟩, rfl⟩⟩

/-- Non-instance: a category with one object is not the category of open–closed boundaries, since
the empty boundary and the circle are two objects of that.
Catalogue: qt-con-natural-inclusion-functors-of-open-and-closed-moduli-categor. -/
theorem isEmpty_boundaryTypeInclusions_dualObj (Λ : Type) :
    IsEmpty (BoundaryTypeInclusions ℚ Λ (DualObj 0) (DualObj 0) (DualObj 0)) := ⟨fun I => by
  obtain ⟨⟨⟩, h⟩ := I.boundary_bijective.2 (emptyB Λ)
  obtain ⟨⟨⟩, h'⟩ := I.boundary_bijective.2 ⟨1, 0, Fin.elim0, Fin.elim0⟩
  exact zero_ne_one (congrArg OpenClosedBoundary.numClosed (h.symm.trans h'))⟩

section Inclusions

variable {R : Type w} [CommRing R] {Λ : Type} {O : Type u₁} [Category.{v₁} O] [Preadditive O]
  [Linear R O] [ChainDGCategory R O] [DGSymmetricMonoidalCategory R O]
  {C : Type u₂} [Category.{v₂} C] [Preadditive C] [Linear R C] [ChainDGCategory R C]
  [DGSymmetricMonoidalCategory R C] {OC : Type u₃} [Category.{v₃} OC] [Preadditive OC]
  [Linear R OC] [ChainDGCategory R OC] [DGSymmetricMonoidalCategory R OC]
  (I : BoundaryTypeInclusions R Λ O C OC)

/-- Every pair of branes has exactly one object of `O` with one open boundary between them.
Catalogue: qt-con-natural-inclusion-functors-of-open-and-closed-moduli-categor. -/
theorem existsUnique_interval (a b : Λ) : ∃! x : O, I.boundary (I.i.obj x) = .interval a b := by
  obtain ⟨y, hy⟩ := I.boundary_bijective.2 (.interval a b)
  obtain ⟨x, rfl⟩ : y ∈ Set.range I.i.obj := by
    rw [I.range_i]
    exact congrArg OpenClosedBoundary.numClosed hy
  exact ⟨x, hy, fun z hz => I.i_injective (I.boundary_bijective.1 (hz.trans hy.symm))⟩

/-- The category `C` has exactly one object for each number of circles.
Catalogue: qt-con-natural-inclusion-functors-of-open-and-closed-moduli-categor. -/
theorem existsUnique_circles (n : ℕ) : ∃! x : C, (I.boundary (I.j.obj x)).numClosed = n := by
  have key (α : OpenClosedBoundary Λ) (hα : α.numOpen = 0) (hn : α.numClosed = n) :
      α = ⟨n, 0, Fin.elim0, Fin.elim0⟩ := by
    obtain ⟨c, o, s, t⟩ := α
    obtain rfl : o = 0 := hα
    obtain rfl : c = n := hn
    congr 1 <;> exact Subsingleton.elim _ _
  obtain ⟨y, hy⟩ := I.boundary_bijective.2 ⟨n, 0, Fin.elim0, Fin.elim0⟩
  obtain ⟨x, rfl⟩ : y ∈ Set.range I.j.obj := by
    rw [I.range_j]
    exact congrArg OpenClosedBoundary.numOpen hy
  exact ⟨x, congrArg OpenClosedBoundary.numClosed hy, fun z hz => I.j_injective
    (I.boundary_bijective.1 ((key _ (I.range_j.subset ⟨z, rfl⟩) hz).trans hy.symm))⟩

/-- Every object of `OC` is an object of `C` beside one of `O`: its circles, then its intervals.
Catalogue: qt-con-natural-inclusion-functors-of-open-and-closed-moduli-categor. -/
theorem exists_tensorObj_eq (x : OC) :
    ∃ (y : C) (z : O), tensorObj (I.j.obj y) (I.i.obj z) = x := by
  rcases hx : I.boundary x with ⟨c, o, s, t⟩
  obtain ⟨y', hy⟩ := I.boundary_bijective.2 ⟨c, 0, Fin.elim0, Fin.elim0⟩
  obtain ⟨z', hz⟩ := I.boundary_bijective.2 ⟨0, o, s, t⟩
  obtain ⟨y, rfl⟩ : y' ∈ Set.range I.j.obj := by
    rw [I.range_j]
    exact congrArg OpenClosedBoundary.numOpen hy
  obtain ⟨z, rfl⟩ : z' ∈ Set.range I.i.obj := by
    rw [I.range_i]
    exact congrArg OpenClosedBoundary.numClosed hz
  refine ⟨y, z, I.boundary_bijective.1 ?_⟩
  rw [I.boundary_tensorObj, hy, hz, hx]
  show (⟨c + 0, 0 + o, Fin.append (m := 0) Fin.elim0 s, Fin.append (m := 0) Fin.elim0 t⟩ :
    OpenClosedBoundary Λ) = ⟨c, o, s, t⟩
  rw [OpenClosedBoundary.mk.injEq, Fin.append_left_nil _ _ rfl, Fin.append_left_nil _ _ rfl]
  refine ⟨rfl, Nat.zero_add o, ?_, ?_⟩ <;> exact (Fin.heq_fun_iff (Nat.zero_add o)).2 fun _ => rfl

end Inclusions

/-- In `ℚ[ε]/ε²` (braiding and associator identities) the symmetry isomorphisms are just `𝟙`.
Catalogue: qt-def-symmetry-subgroupoid-symob-a-and-its-linearisation-symobk-a. -/
theorem isSymmetryIso_iff (c : ℚ) {X Y : DualObj c} (f : X ⟶ Y) :
    IsSymmetryIso f ↔ f = ((1 : ℚ), (0 : ℚ)) := by
  constructor
  · intro h
    induction h with
    | id => rfl
    | braiding_hom => rfl
    | associator_hom => rfl
    | associator_inv => rfl
    | tensor _ _ ih₁ ih₂ => rw [ih₁, ih₂]; exact dmul_one_left _
    | comp _ _ ih₁ ih₂ => rw [ih₁, ih₂]; exact dmul_one_left _
  · rintro rfl
    exact IsSymmetryIso.id X

/-- `SymObK` is the span, strictly bigger than `SymOb`: `2 · 𝟙` is in `SymObK`, not in `SymOb`.
Catalogue: qt-def-symmetry-subgroupoid-symob-a-and-its-linearisation-symobk-a. -/
theorem two_mem_symmetrySpan_not_mem_symmetryIsos (c : ℚ) :
    @symmetrySpan ℚ _ (DualObj c) _ _ _ _ _ .star .star ((2 : ℚ), (0 : ℚ)) ∧
      ¬ @symmetryIsos ℚ _ (DualObj c) _ _ _ _ _ .star .star ((2 : ℚ), (0 : ℚ)) := by
  refine ⟨?_, fun h => ?_⟩
  · have e : (((2 : ℚ), (0 : ℚ)) : (DualObj.star : DualObj c) ⟶ .star) =
        (2 : ℚ) • 𝟙 (DualObj.star : DualObj c) :=
      Prod.ext (by change (2 : ℚ) = 2 * 1; norm_num) (by change (0 : ℚ) = 2 * 0; norm_num)
    show _ ∈ Submodule.span ℚ _
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (IsSymmetryIso.id _))
  · have := congrArg _root_.Prod.fst ((isSymmetryIso_iff c _).1 h)
    norm_num at this

/-- On closed morphisms `Homologous` is `boundaryRel`, the relation defining the homology category.
Catalogue: qt-con-the-homotopy-universal-open-closed-tcft-n-associated-to-an-o. -/
theorem boundaryRel_iff_homologous {R : Type w} [CommRing R] {B : Type u₂} [Category.{v₂} B]
    [Preadditive B] [Linear R B] [ChainDGCategory R B] {X Y : WideSubcategory (closed B)}
    (f g : X ⟶ Y) : boundaryRel B f g ↔ Homologous f.hom g.hom :=
  Iff.rfl

/-- The differential lowers the degree of each component by one. -/
theorem d_component {R : Type w} [CommRing R] {B : Type u₂} [Category.{v₂} B]
    [Preadditive B] [Linear R B] [ChainDGCategory R B] {X Y : B} (h : X ⟶ Y) (n : ℤ) :
    d X Y (DirectSum.decompose (homDeg X Y) h n) =
      DirectSum.decompose (homDeg X Y) (d X Y h) (n - 1) := by
  refine DirectSum.Decomposition.inductionOn (homDeg X Y) (by simp) (fun {m} f => ?_)
    (fun a b ha hb => by simp [DirectSum.decompose_add, ha, hb]) h
  by_cases hm : m = n
  · subst hm
    rw [DirectSum.decompose_of_mem_same _ f.2, DirectSum.decompose_of_mem_same _ (d_mem f.2)]
  · rw [DirectSum.decompose_of_mem_ne _ f.2 hm,
      DirectSum.decompose_of_mem_ne _ (d_mem f.2) (by omega), map_zero]

/-- On closed morphisms of degree `0`, `Homologous` is `zeroBoundaryRel`, the relation defining
`H₀`.
Catalogue: qt-con-the-homotopy-universal-open-closed-tcft-n-associated-to-an-o. -/
theorem zeroBoundaryRel_iff_homologous {R : Type w} [CommRing R] {B : Type u₂} [Category.{v₂} B]
    [Preadditive B] [Linear R B] [ChainDGCategory R B] {X Y : ZeroCycleCategory B}
    (f g : X ⟶ Y) : zeroBoundaryRel B f g ↔ Homologous f.hom g.hom := by
  refine ⟨fun ⟨h, _, e⟩ => ⟨h, e⟩, fun ⟨h, e⟩ =>
    ⟨DirectSum.decompose (homDeg X.obj Y.obj) h 1, SetLike.coe_mem _, ?_⟩⟩
  rw [d_component, e, sub_self]
  exact DirectSum.decompose_of_mem_same _ (sub_mem f.property.1 g.property.1)

end CategoryTheory.TCFTSanity

namespace Given_330d77e6

namespace GivenExample

def target : Prop :=
    ∃ (R : Type)
      (inst1 : CommRing.{0} R)
      (A : Type)
      (inst3 : CategoryTheory.Category.{0, 0} A)
      (inst4 : CategoryTheory.Preadditive.{0, 0} A)
      (inst5 : CategoryTheory.Linear.{0, 0, 0} R A)
      (inst6 : CategoryTheory.ChainDGCategory.{0, 0, 0} R A)
      (inst7 : CategoryTheory.DGSymmetricMonoidalCategory.{0, 0, 0} R A)
      (B : Type)
      (inst9 : CategoryTheory.Category.{0, 0} B)
      (inst10 : CategoryTheory.Preadditive.{0, 0} B)
      (inst11 : CategoryTheory.Linear.{0, 0, 0} R B)
      (inst12 : CategoryTheory.ChainDGCategory.{0, 0, 0} R B)
      (inst13 : CategoryTheory.DGSymmetricMonoidalCategory.{0, 0, 0} R B),
      Nontrivial.{0} R ∧
      Nontrivial.{0} A ∧
      Nontrivial.{0} B ∧
      ∃ (s : CategoryTheory.ClosedTCFT.{0, 0, 0, 0, 0} R A B),
      ∃ (X : A) (Y : A),
        (¬ CategoryTheory.IsIso (s.μ X Y)) ∧
        ∀ (Z : B),
          (Z = CategoryTheory.DGSymmetricMonoidalCategory.tensorObj (R := R) (s.obj X) (s.obj Y) ∨
            Z = s.obj (CategoryTheory.DGSymmetricMonoidalCategory.tensorObj (R := R) X Y)) →
          ¬ ∃ (h : Quiver.Hom Z Z),
            h ∈ CategoryTheory.ChainDGCategory.homDeg (R := R) Z Z 1 ∧
            CategoryTheory.ChainDGCategory.d (R := R) Z Z h = CategoryTheory.CategoryStruct.id Z

end GivenExample

namespace TCFTEx

open CategoryTheory

/-- Objects. -/
inductive Obj : Type
  | a : Obj
  | b : Obj

/-- Multiplication of dual numbers `x + y ε`, `ε ^ 2 = 0`. -/
def mul (f g : ℤ × ℤ) : ℤ × ℤ := (f.1 * g.1, f.1 * g.2 + f.2 * g.1)

theorem one_mul' (f : ℤ × ℤ) : mul (1, 0) f = f := by
  ext <;> simp [mul]

theorem mul_one' (f : ℤ × ℤ) : mul f (1, 0) = f := by
  ext <;> simp [mul]

theorem mul_assoc' (f g h : ℤ × ℤ) : mul (mul f g) h = mul f (mul g h) := by
  ext <;> simp [mul] <;> ring

theorem mul_comm' (f g : ℤ × ℤ) : mul f g = mul g f := by
  ext <;> simp [mul] <;> ring

theorem add_mul' (f f' g : ℤ × ℤ) : mul (f + f') g = mul f g + mul f' g := by
  ext <;> simp [mul] <;> ring

theorem mul_add' (f g g' : ℤ × ℤ) : mul f (g + g') = mul f g + mul f g' := by
  ext <;> simp [mul] <;> ring

theorem smul_mul' (r : ℤ) (f g : ℤ × ℤ) : mul (r • f) g = r • mul f g := by
  ext <;> simp [mul] <;> ring

theorem mul_smul' (f : ℤ × ℤ) (r : ℤ) (g : ℤ × ℤ) : mul f (r • g) = r • mul f g := by
  ext <;> simp [mul] <;> ring

instance instCategory : Category Obj where
  Hom _ _ := ℤ × ℤ
  id _ := (1, 0)
  comp f g := mul f g
  id_comp := one_mul'
  comp_id := mul_one'
  assoc := mul_assoc'

instance instPreadditive : Preadditive Obj where
  homGroup _ _ := inferInstanceAs (AddCommGroup (ℤ × ℤ))
  add_comp _ _ _ f f' g := add_mul' f f' g
  comp_add _ _ _ f g g' := mul_add' f g g'

instance instLinear : Linear ℤ Obj where
  homModule _ _ := inferInstanceAs (Module ℤ (ℤ × ℤ))
  smul_comp _ _ _ r f g := smul_mul' r f g
  comp_smul _ _ _ f r g := mul_smul' f r g

/-- The degree `n` part: degree `0` is the first coordinate, degree `1` is the second. -/
def deg (n : ℤ) : Submodule ℤ (ℤ × ℤ) where
  carrier := {x | (n ≠ 0 → x.1 = 0) ∧ (n ≠ 1 → x.2 = 0)}
  add_mem' := by
    intro x y hx hy
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp [hx.1 h, hy.1 h]
    · simp [hx.2 h, hy.2 h]
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' := by
    intro c x hx
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp [hx.1 h]
    · simp [hx.2 h]

/-- The differential `d (x + y ε) = 3 y`. -/
def dLin : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) where
  toFun x := (3 * x.2, 0)
  map_add' := by
    intro x y
    ext
    · simp
      ring
    · simp
  map_smul' := by
    intro c x
    ext
    · simp
      ring
    · simp

theorem dLin_apply (x : ℤ × ℤ) : dLin x = (3 * x.2, 0) := rfl

/-- Projection to degree `0`. -/
def p0 : (ℤ × ℤ) →+ deg 0 where
  toFun x := ⟨(x.1, 0), ⟨fun h => absurd rfl h, fun _ => rfl⟩⟩
  map_zero' := rfl
  map_add' := by
    intro x y
    ext <;> simp

/-- Projection to degree `1`. -/
def p1 : (ℤ × ℤ) →+ deg 1 where
  toFun x := ⟨(0, x.2), ⟨fun _ => rfl, fun h => absurd rfl h⟩⟩
  map_zero' := rfl
  map_add' := by
    intro x y
    ext <;> simp

/-- The decomposition map. -/
noncomputable def dec : (ℤ × ℤ) →+ DirectSum ℤ fun i => deg i :=
  (DirectSum.of (fun i => deg i) 0).comp p0 + (DirectSum.of (fun i => deg i) 1).comp p1

theorem dec_left : (DirectSum.coeAddMonoidHom deg).comp dec = AddMonoidHom.id _ := by
  ext x <;> simp [dec, p0, p1]

theorem dec_apply (x : ℤ × ℤ) :
    dec x = DirectSum.of (fun i => deg i) 0 (p0 x) + DirectSum.of (fun i => deg i) 1 (p1 x) :=
  rfl

theorem p0_zero_snd (u : ℤ) (h : (u, (0 : ℤ)) ∈ deg 0) : p0 (u, 0) = ⟨(u, 0), h⟩ := rfl

theorem p1_zero_snd (u : ℤ) : p1 (u, 0) = 0 := rfl

theorem p0_zero_fst (v : ℤ) : p0 (0, v) = 0 := rfl

theorem p1_zero_fst (v : ℤ) (h : ((0 : ℤ), v) ∈ deg 1) : p1 (0, v) = ⟨(0, v), h⟩ := rfl

theorem dec_right : dec.comp (DirectSum.coeAddMonoidHom deg) = AddMonoidHom.id _ := by
  refine DirectSum.addHom_ext fun i y => ?_
  rw [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply, dec_apply]
  obtain ⟨⟨u, v⟩, hy⟩ := y
  have h1 : i ≠ 0 → u = 0 := hy.1
  have h2 : i ≠ 1 → v = 0 := hy.2
  by_cases hi0 : i = 0
  · subst hi0
    have hv : v = 0 := h2 (by decide)
    subst hv
    rw [p1_zero_snd, map_zero, add_zero, p0_zero_snd u hy]
  · by_cases hi1 : i = 1
    · subst hi1
      have hu : u = 0 := h1 (by decide)
      subst hu
      rw [p0_zero_fst, map_zero, zero_add, p1_zero_fst v hy]
    · have hu : u = 0 := h1 hi0
      have hv : v = 0 := h2 hi1
      subst hu
      subst hv
      rw [p0_zero_fst, p1_zero_snd, map_zero, map_zero, add_zero]
      exact (map_zero (DirectSum.of (fun i => deg i) i)).symm

@[instance_reducible]
noncomputable def degDecomp : DirectSum.Decomposition deg :=
  DirectSum.Decomposition.ofAddHom deg dec dec_left dec_right

theorem one_mem_deg : ((1 : ℤ), (0 : ℤ)) ∈ deg 0 := ⟨fun h => absurd rfl h, fun _ => rfl⟩

theorem two_mem_deg : ((2 : ℤ), (0 : ℤ)) ∈ deg 0 := ⟨fun h => absurd rfl h, fun _ => rfl⟩

theorem eps_mem_deg : ((0 : ℤ), (1 : ℤ)) ∈ deg 1 := ⟨fun _ => rfl, fun h => absurd rfl h⟩

theorem mul_mem_deg {p q : ℤ} {f g : ℤ × ℤ} (hf : f ∈ deg p) (hg : g ∈ deg q) :
    mul f g ∈ deg (p + q) := by
  obtain ⟨a, b⟩ := f
  obtain ⟨a', b'⟩ := g
  have hf1 : p ≠ 0 → a = 0 := hf.1
  have hf2 : p ≠ 1 → b = 0 := hf.2
  have hg1 : q ≠ 0 → a' = 0 := hg.1
  have hg2 : q ≠ 1 → b' = 0 := hg.2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · show a * a' = 0
    by_cases hp : p = 0
    · have hq : q ≠ 0 := by omega
      rw [hg1 hq, mul_zero]
    · rw [hf1 hp, zero_mul]
  · show a * b' + b * a' = 0
    by_cases hp : p = 0
    · have hq : q ≠ 1 := by omega
      have hp1 : p ≠ 1 := by omega
      rw [hg2 hq, hf2 hp1, mul_zero, zero_mul, add_zero]
    · by_cases hq : q = 0
      · have hp1 : p ≠ 1 := by omega
        have hq1 : q ≠ 1 := by omega
        rw [hg2 hq1, hf2 hp1, mul_zero, zero_mul, add_zero]
      · rw [hf1 hp, hg1 hq, mul_zero, zero_mul, add_zero]

theorem dLin_mem_deg {n : ℤ} {f : ℤ × ℤ} (hf : f ∈ deg n) : dLin f ∈ deg (n - 1) := by
  refine ⟨fun h => ?_, fun _ => rfl⟩
  have hn : n ≠ 1 := by omega
  show 3 * f.2 = 0
  rw [hf.2 hn, mul_zero]

theorem dLin_dLin (f : ℤ × ℤ) : dLin (dLin f) = 0 := by
  ext <;> simp [dLin_apply]

theorem dLin_one : dLin ((1 : ℤ), (0 : ℤ)) = 0 := by
  ext <;> simp [dLin_apply]

theorem dLin_two : dLin ((2 : ℤ), (0 : ℤ)) = 0 := by
  ext <;> simp [dLin_apply]

theorem fst_eq_zero_of_odd {p : ℤ} {f : ℤ × ℤ} (hf : f ∈ deg p) (hp : Odd p) : f.1 = 0 :=
  hf.1 (fun h => by subst h; exact absurd hp (by decide))

theorem snd_eq_zero_of_even {p : ℤ} {f : ℤ × ℤ} (hf : f ∈ deg p) (hp : Even p) : f.2 = 0 :=
  hf.2 (fun h => by subst h; exact absurd hp (by decide))

/-- Leibniz rule, sign on the right factor. -/
theorem dLin_mul_right (f : ℤ × ℤ) {g : ℤ × ℤ} {q : ℤ} (hg : g ∈ deg q) :
    dLin (mul f g) = mul f (dLin g) + q.negOnePow • mul (dLin f) g := by
  obtain ⟨a, b⟩ := f
  obtain ⟨a', b'⟩ := g
  rcases Int.even_or_odd q with hq | hq
  · have hb' : b' = 0 := snd_eq_zero_of_even hg hq
    subst hb'
    rw [Int.negOnePow_even q hq, one_smul]
    ext <;> simp [mul, dLin_apply]
    ring
  · have ha' : a' = 0 := fst_eq_zero_of_odd hg hq
    subst ha'
    rw [Int.negOnePow_odd q hq, Units.neg_smul, one_smul]
    ext <;> simp [mul, dLin_apply] <;> ring

/-- Leibniz rule, sign on the left factor. -/
theorem dLin_mul_left {f : ℤ × ℤ} (g : ℤ × ℤ) {p : ℤ} (hf : f ∈ deg p) :
    dLin (mul f g) = mul (dLin f) g + p.negOnePow • mul f (dLin g) := by
  obtain ⟨a, b⟩ := f
  obtain ⟨a', b'⟩ := g
  rcases Int.even_or_odd p with hp | hp
  · have hb : b = 0 := snd_eq_zero_of_even hf hp
    subst hb
    rw [Int.negOnePow_even p hp, one_smul]
    ext <;> simp [mul, dLin_apply]
    ring
  · have ha : a = 0 := fst_eq_zero_of_odd hf hp
    subst ha
    rw [Int.negOnePow_odd p hp, Units.neg_smul, one_smul]
    ext <;> simp [mul, dLin_apply] <;> ring

/-- Graded commutativity. -/
theorem mul_comm_sign {p q : ℤ} {f g : ℤ × ℤ} (hf : f ∈ deg p) (hg : g ∈ deg q) :
    mul f g = (p * q).negOnePow • mul g f := by
  obtain ⟨a, b⟩ := f
  obtain ⟨a', b'⟩ := g
  rcases Int.even_or_odd (p * q) with h | h
  · rw [Int.negOnePow_even _ h, one_smul]
    exact mul_comm' _ _
  · rw [Int.odd_mul] at h
    have ha : a = 0 := fst_eq_zero_of_odd hf h.1
    have ha' : a' = 0 := fst_eq_zero_of_odd hg h.2
    subst ha
    subst ha'
    rw [Int.negOnePow_odd _ (Int.odd_mul.mpr h), Units.neg_smul, one_smul]
    ext <;> simp [mul]

/-- Interchange law with its sign. -/
theorem mul_mul_sign {p q : ℤ} {f : ℤ × ℤ} (f' g : ℤ × ℤ) {g' : ℤ × ℤ}
    (hf : f ∈ deg p) (hg' : g' ∈ deg q) :
    mul (mul f g) (mul f' g') = (p * q).negOnePow • mul (mul f f') (mul g g') := by
  obtain ⟨a, b⟩ := f
  obtain ⟨c, d⟩ := g'
  rcases Int.even_or_odd (p * q) with h | h
  · rw [Int.negOnePow_even _ h, one_smul]
    ext <;> simp [mul] <;> ring
  · have h' := Int.odd_mul.mp h
    have ha : a = 0 := fst_eq_zero_of_odd hf h'.1
    have hc : c = 0 := fst_eq_zero_of_odd hg' h'.2
    subst ha
    subst hc
    rw [Int.negOnePow_odd _ h, Units.neg_smul, one_smul]
    ext <;> simp [mul]

noncomputable instance instChainDG : ChainDGCategory ℤ Obj where
  homDeg _ _ := deg
  decomposition _ _ := degDecomp
  d _ _ := dLin
  d_mem := fun hf => dLin_mem_deg hf
  d_d := fun f => dLin_dLin f
  id_mem _ := one_mem_deg
  comp_mem := fun hf hg => mul_mem_deg hf hg
  d_comp := fun f _ hg => dLin_mul_right f hg

/-- The multiplication as a bilinear map. -/
def mulLin : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) :=
  LinearMap.mk₂ ℤ mul add_mul' smul_mul' mul_add' (fun c m n => mul_smul' m c n)

theorem mul_assoc_one (f g h : ℤ × ℤ) :
    mul (mul (mul f g) h) (1, 0) = mul (1, 0) (mul f (mul g h)) := by
  rw [mul_one', one_mul', mul_assoc']

theorem mul_comm_sign_one {p q : ℤ} {f g : ℤ × ℤ} (hf : f ∈ deg p) (hg : g ∈ deg q) :
    mul (mul f g) (1, 0) = (p * q).negOnePow • mul (1, 0) (mul g f) := by
  rw [mul_one', one_mul']
  exact mul_comm_sign hf hg

noncomputable instance instDGSM : DGSymmetricMonoidalCategory ℤ Obj where
  tensorObj _ _ := Obj.a
  tensorHom := mulLin
  tensorHom_mem := fun hf hg => mul_mem_deg hf hg
  d_tensorHom := fun g hf => dLin_mul_left g hf
  tensorHom_id _ _ := rfl
  tensorHom_comp := fun f' g _ hf hg' => mul_mul_sign f' g hf hg'
  associator _ _ _ := Iso.refl _
  associator_mem _ _ _ := ⟨one_mem_deg, dLin_one⟩
  associator_naturality := fun f g h => mul_assoc_one f g h
  braiding _ _ := Iso.refl _
  braiding_mem _ _ := ⟨one_mem_deg, dLin_one⟩
  braiding_naturality := fun hf hg => mul_comm_sign_one hf hg
  pentagon _ _ _ _ := rfl
  hexagon _ _ _ := rfl
  symmetry _ _ := rfl

/-- The morphism `2`. -/
def two (X Y : Obj) : X ⟶ Y := ((2 : ℤ), (0 : ℤ))

/-- The morphism `ε`. -/
def eps (X Y : Obj) : X ⟶ Y := ((0 : ℤ), (1 : ℤ))

theorem two_closed (X Y : Obj) : ChainDGCategory.closedDegZero Obj (two X Y) :=
  ⟨two_mem_deg, dLin_two⟩

/-- The identity functor, with structure maps multiplication by `2`. -/
noncomputable def F : DGSymmetricMonoidalFunctor ℤ Obj Obj where
  toFunctor := 𝟭 Obj
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_mem := fun h => h
  map_d := fun _ => rfl
  μ _ _ := two _ _
  μ_mem _ _ := two_closed _ _
  μ_natural := fun f g => mul_comm' (mul f g) (2, 0)
  associativity _ _ _ := rfl
  symmetry _ _ := rfl

theorem quot_comp_eq_id {X Y : ChainDGCategory.ZeroCycleCategory Obj} (f : X ⟶ Y) (g : Y ⟶ X)
    (h : ChainDGCategory.zeroBoundaryRel Obj (f ≫ g) (𝟙 X)) :
    (Quotient.functor (ChainDGCategory.zeroBoundaryRel Obj)).map f ≫
      (Quotient.functor (ChainDGCategory.zeroBoundaryRel Obj)).map g = 𝟙 _ := by
  rw [← CategoryTheory.Functor.map_comp, CategoryTheory.Quotient.sound _ h,
    CategoryTheory.Functor.map_id]

theorem F_isHSplit : F.IsHSplit := by
  intro X Y
  show IsIso _
  refine ⟨⟨(Quotient.functor _).map ⟨two _ _, two_closed _ _⟩, ?_, ?_⟩⟩
  · exact quot_comp_eq_id _ _ ⟨eps _ _, eps_mem_deg, rfl⟩
  · exact quot_comp_eq_id _ _ ⟨eps _ _, eps_mem_deg, rfl⟩

/-- The closed TCFT. -/
noncomputable def T : ClosedTCFT ℤ Obj Obj where
  toDGSymmetricMonoidalFunctor := F
  isHSplit := F_isHSplit

theorem not_isIso_two (X Y : Obj) : ¬ IsIso (two X Y) := by
  rintro ⟨⟨a, b⟩, h, -⟩
  have h1 : (2 : ℤ) * a = 1 := congrArg Prod.fst h
  omega

theorem not_contractible (Z : Obj) :
    ¬ ∃ h : Z ⟶ Z, h ∈ ChainDGCategory.homDeg (R := ℤ) Z Z 1 ∧
      ChainDGCategory.d (R := ℤ) Z Z h = 𝟙 Z := by
  rintro ⟨⟨a, b⟩, -, h⟩
  have h1 : (3 : ℤ) * b = 1 := congrArg Prod.fst h
  omega

end TCFTEx

theorem GivenExample.solution : GivenExample.target :=
  ⟨ℤ, inferInstance, TCFTEx.Obj, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, TCFTEx.Obj, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨⟨TCFTEx.Obj.a, TCFTEx.Obj.b, TCFTEx.Obj.noConfusion⟩⟩,
    ⟨⟨TCFTEx.Obj.a, TCFTEx.Obj.b, TCFTEx.Obj.noConfusion⟩⟩, TCFTEx.T, TCFTEx.Obj.a, TCFTEx.Obj.a,
    TCFTEx.not_isIso_two _ _, fun Z _ => TCFTEx.not_contractible Z⟩

end Given_330d77e6

namespace CategoryTheory.TCFTSanity

open ChainDGCategory DGSymmetricMonoidalCategory OpenClosedBoundary

/-- The union of the boundary with one closed part and one open boundary from `5` to `6` and the
boundary with two closed parts and one open boundary from `7` to `8` has `1 + 2 = 3` closed parts
and the two open boundaries `5 → 6`, then `7 → 8`, in this order. A union that dropped a closed
count, returned one argument, or put the boundaries of the second argument first would fail.
Catalogue: qt-def-the-single-open-boundary-object-1-2-of-o-d. -/
theorem union_five_six_seven_eight :
    (⟨1, 1, ![5], ![6]⟩ : OpenClosedBoundary ℕ).union ⟨2, 1, ![7], ![8]⟩ =
      ⟨3, 2, ![5, 7], ![6, 8]⟩ := by
  show (⟨1 + 2, 1 + 1, Fin.append ![5] ![7], Fin.append ![6] ![8]⟩ : OpenClosedBoundary ℕ) = _
  congr 1 <;> funext i <;> fin_cases i <;> rfl

/-- The object `{3, 5}` has no closed part and exactly one open boundary, which starts at the
label `3` and ends at the label `5`. An interval with its ends exchanged, a constant label, or a
wrong count of boundaries would fail.
Catalogue: qt-def-the-single-open-boundary-object-1-2-of-o-d. -/
theorem interval_three_five : interval (3 : ℕ) 5 = ⟨0, 1, ![3], ![5]⟩ := by
  show (⟨0, 1, fun _ => 3, fun _ => 5⟩ : OpenClosedBoundary ℕ) = _
  congr 1 <;> funext i <;> fin_cases i <;> rfl

/-- In the acyclic `ℚ[ε]/ε²` (`|ε| = 1`, `d ε = 1`), the unit `1` is homologous to `0`, since
`1 - 0 = d ε`; but `ε` is not homologous to `0`, since every boundary `d (a + b ε) = b` has no
`ε` part.
Catalogue: qt-con-the-homotopy-universal-open-closed-tcft-n-associated-to-an-o. -/
theorem homologous_one_not_eps_acyclic :
    Homologous (X := (DualObj.star : DualObj 1)) (Y := .star) ((1 : ℚ), (0 : ℚ)) 0 ∧
      ¬ Homologous (DualObj.eps 1) 0 := by
  refine ⟨⟨((0 : ℚ), (1 : ℚ)), ?_⟩, ?_⟩
  · exact Prod.ext (by simp) (by simp)
  · rintro ⟨h, e⟩
    have := congrArg _root_.Prod.snd e
    simp [DualObj.eps] at this

/-- The identity symmetric monoidal functor of the acyclic `ℚ[ε]/ε²` sends `ε` to `ε`, and its
structure map `μ` is the unit `1`, not `0`. A functor that killed `ε`, or a structure map `0`,
would fail.
Catalogue: qt-def-closed-topological-conformal-field-theory. -/
theorem dgsmId_map_eps_μ_ne_zero :
    (DGSymmetricMonoidalFunctor.id ℚ (DualObj 1)).map (DualObj.eps 1) = DualObj.eps 1 ∧
      (DGSymmetricMonoidalFunctor.id ℚ (DualObj 1)).μ .star .star ≠ 0 := by
  refine ⟨rfl, fun h => ?_⟩
  have := congrArg _root_.Prod.fst h
  change (1 : ℚ) = 0 at this
  exact one_ne_zero this

/-- Pulling back the identity of the acyclic `ℚ[ε]/ε²` with `μ = 3` along the identity with
`μ = 2` gives the structure map `μ_Ψ ≫ Ψ(μ_f) = 3 · 2 = 6`. A composite that kept only one of the
two structure maps (`2` or `3`), or put `μ = 1`, would fail.
Catalogue: qt-def-open-topological-conformal-field-theory. -/
theorem dgsmComp_scale_two_three_μ :
    ((scaleDGSM 1 2).comp (scaleDGSM 1 3)).μ .star .star = ((6 : ℚ), (0 : ℚ)) := by
  change dmul ((3 : ℚ), (0 : ℚ)) ((2 : ℚ), (0 : ℚ)) = ((6 : ℚ), (0 : ℚ))
  exact Prod.ext (by simp [dmul]; norm_num) (by simp [dmul])

/-- On the two-object closed TCFT over `ℤ` with `μ = 2` and `d ε = 3`, the identity is an
endomorphism; but no endomorphism has component `2` at the first object: compatibility with `μ`
at that object asks `2 · 2 = (2 · 2) · 2`, that is `4 = 8`. A notion of morphism that forgot `μ`
would allow multiplication by `2`.
Catalogue: qt-def-closed-topological-conformal-field-theory. -/
theorem closedTCFTHom_twoTCFT_id_not_two :
    (∃ η : ClosedTCFT.Hom Given_330d77e6.TCFTEx.T
        Given_330d77e6.TCFTEx.T,
      η.app .a = ((1 : ℤ), (0 : ℤ))) ∧
    ¬ ∃ η : ClosedTCFT.Hom Given_330d77e6.TCFTEx.T
        Given_330d77e6.TCFTEx.T,
      η.app .a = ((2 : ℤ), (0 : ℤ)) := by
  refine ⟨⟨idHom _, rfl⟩, ?_⟩
  rintro ⟨η, hη⟩
  have e := η.app_μ .a .a
  change Given_330d77e6.TCFTEx.mul ((2 : ℤ), (0 : ℤ)) (η.app .a) =
    Given_330d77e6.TCFTEx.mul
      (Given_330d77e6.TCFTEx.mul (η.app .a) (η.app .a)) ((2 : ℤ), (0 : ℤ)) at e
  rw [hη] at e
  have := congrArg _root_.Prod.fst e
  simp [Given_330d77e6.TCFTEx.mul] at this

/-- In the acyclic `ℚ[ε]/ε²`, whose braiding and associator are identities, the unit `1` is a
symmetry isomorphism, but `-1`, an isomorphism with inverse `-1`, is not. A class holding every
map, or every isomorphism, would fail.
Catalogue: qt-def-symmetry-subgroupoid-symob-a-and-its-linearisation-symobk-a. -/
theorem symmetryIsos_one_not_neg_one :
    @symmetryIsos ℚ _ (DualObj 1) _ _ _ _ _ .star .star ((1 : ℚ), (0 : ℚ)) ∧
      ¬ @symmetryIsos ℚ _ (DualObj 1) _ _ _ _ _ .star .star ((-1 : ℚ), (0 : ℚ)) := by
  have key : ∀ {X Y : DualObj 1} (f : X ⟶ Y), IsSymmetryIso f → f = ((1 : ℚ), (0 : ℚ)) := by
    intro X Y f h
    induction h with
    | id => rfl
    | braiding_hom => rfl
    | associator_hom => rfl
    | associator_inv => rfl
    | tensor _ _ ih₁ ih₂ => rw [ih₁, ih₂]; exact dmul_one_left _
    | comp _ _ ih₁ ih₂ => rw [ih₁, ih₂]; exact dmul_one_left _
  refine ⟨IsSymmetryIso.id (DualObj.star : DualObj 1), fun h => ?_⟩
  have := congrArg _root_.Prod.fst (key _ h)
  norm_num at this

/-- In the acyclic `ℚ[ε]/ε²` the span of the symmetry isomorphisms is the line `ℚ · 1`: it holds
`2 = 2 · 1` but not `ε`. A span of all maps, or of all isomorphisms (`ε = (1 + ε) - 1`), would
hold `ε`; the symmetry isomorphisms alone would miss `2`.
Catalogue: qt-def-symmetry-subgroupoid-symob-a-and-its-linearisation-symobk-a. -/
theorem symmetrySpan_two_not_eps :
    @symmetrySpan ℚ _ (DualObj 1) _ _ _ _ _ .star .star ((2 : ℚ), (0 : ℚ)) ∧
      ¬ @symmetrySpan ℚ _ (DualObj 1) _ _ _ _ _ .star .star (DualObj.eps 1) := by
  have key : ∀ {X Y : DualObj 1} (f : X ⟶ Y), IsSymmetryIso f → f = ((1 : ℚ), (0 : ℚ)) := by
    intro X Y f h
    induction h with
    | id => rfl
    | braiding_hom => rfl
    | associator_hom => rfl
    | associator_inv => rfl
    | tensor _ _ ih₁ ih₂ => rw [ih₁, ih₂]; exact dmul_one_left _
    | comp _ _ ih₁ ih₂ => rw [ih₁, ih₂]; exact dmul_one_left _
  have hs : {g : (DualObj.star : DualObj 1) ⟶ .star | IsSymmetryIso g} =
      {((1 : ℚ), (0 : ℚ))} := Set.ext fun g => ⟨fun h => key g h, fun e => by
        rw [Set.mem_singleton_iff] at e
        subst e
        exact IsSymmetryIso.id _⟩
  refine ⟨?_, fun h => ?_⟩
  · change ((2 : ℚ), (0 : ℚ)) ∈ Submodule.span ℚ _
    rw [hs, Submodule.mem_span_singleton]
    exact ⟨2, Prod.ext (by change (2 : ℚ) * 1 = 2; norm_num)
      (by change (2 : ℚ) * 0 = 0; norm_num)⟩
  change DualObj.eps 1 ∈ Submodule.span ℚ _ at h
  rw [hs, Submodule.mem_span_singleton] at h
  obtain ⟨a, ha⟩ := h
  have := congrArg _root_.Prod.snd ha
  change a * 0 = 1 at this
  simp at this

end CategoryTheory.TCFTSanity

namespace CategoryTheory.TCFTSanity

universe w'

open ChainDGCategory DGSymmetricMonoidalCategory

/-- The parameters of a closed TCFT are free: for every ring `R` and every dgsm category `A`, the
identity functor of `A` is a closed TCFT `A → A`, so the definition does not tie `A` to `C^d`
nor `B` to `Comp_K`, and an example on such stand-ins checks the h-split clause only.
Catalogue: qt-def-closed-topological-conformal-field-theory. -/
theorem nonempty_closedTCFT_self {R : Type w} [CommRing R] (A : Type u₁) [Category.{v₁} A]
    [Preadditive A] [Linear R A] [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] :
    Nonempty (ClosedTCFT R A A) :=
  ⟨⟨.id R A, isHSplit_id⟩⟩

/-- A quasi-isomorphism can be inverted up to boundaries. -/
theorem exists_inverse_of_quasiIso {R : Type w} [CommRing R] {B : Type u₂} [Category.{v₂} B]
    [Preadditive B] [Linear R B] [ChainDGCategory R B] {P Q : ZeroCycleCategory B} {f : P ⟶ Q}
    (hf : quasiIso B f) : ∃ g : Q ⟶ P,
      Homologous (f.hom ≫ g.hom) (𝟙 P.obj) ∧ Homologous (g.hom ≫ f.hom) (𝟙 Q.obj) := by
  obtain ⟨g', h₁, h₂⟩ : IsIso ((Quotient.functor (zeroBoundaryRel B)).map f) := hf
  obtain ⟨g, rfl⟩ := (Quotient.functor (zeroBoundaryRel B)).map_surjective g'
  refine ⟨g, (zeroBoundaryRel_iff_homologous (f ≫ g) (𝟙 P)).1
    ((Quotient.functor_map_eq_iff _ _ _).1 ?_), (zeroBoundaryRel_iff_homologous (g ≫ f) (𝟙 Q)).1
    ((Quotient.functor_map_eq_iff _ _ _).1 ?_)⟩
  · rw [CategoryTheory.Functor.map_comp, h₁, CategoryTheory.Functor.map_id]
  · rw [CategoryTheory.Functor.map_comp, h₂, CategoryTheory.Functor.map_id]

/-- The comparison maps of an h-split functor can be inverted up to boundaries. -/
theorem exists_inverse_of_isHSplit {R : Type w} [CommRing R] {A : Type u₁} [Category.{v₁} A]
    [Preadditive A] [Linear R A] [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A]
    {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear R B] [ChainDGCategory R B]
    [DGSymmetricMonoidalCategory R B] {F : DGSymmetricMonoidalFunctor R A B} (hF : F.IsHSplit)
    (X Y : A) : ∃ ν : F.obj (tensorObj X Y) ⟶ tensorObj (F.obj X) (F.obj Y),
      Homologous (F.μ X Y ≫ ν) (𝟙 _) ∧ Homologous (ν ≫ F.μ X Y) (𝟙 _) :=
  have ⟨g, h⟩ := exists_inverse_of_quasiIso (hF X Y)
  ⟨g.hom, h⟩

/-- The comparison maps of a closed TCFT can be inverted up to boundaries. -/
theorem exists_inverse_closedTCFT {R : Type w} [CommRing R] {A : Type u₁} [Category.{v₁} A]
    [Preadditive A] [Linear R A] [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A]
    {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear R B] [ChainDGCategory R B]
    [DGSymmetricMonoidalCategory R B] (Φ : ClosedTCFT R A B) (X Y : A) :
    ∃ ν : Φ.obj (tensorObj X Y) ⟶ tensorObj (Φ.obj X) (Φ.obj Y),
      Homologous (Φ.μ X Y ≫ ν) (𝟙 _) ∧ Homologous (ν ≫ Φ.μ X Y) (𝟙 _) :=
  exists_inverse_of_isHSplit Φ.isHSplit X Y

/-- The comparison maps of an open-closed TCFT can be inverted up to boundaries. -/
theorem exists_inverse_openClosedTCFT {R : Type w} [CommRing R] {B : Type u₂} [Category.{v₂} B]
    [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]
    {OC : Type w' → Type u₃} [∀ Λ, Category.{v₃} (OC Λ)] [∀ Λ, Preadditive (OC Λ)]
    [∀ Λ, Linear R (OC Λ)] [∀ Λ, ChainDGCategory R (OC Λ)]
    [∀ Λ, DGSymmetricMonoidalCategory R (OC Λ)] (Φ : OpenClosedTCFT R B OC) (X Y : OC Φ.Λ) :
    ∃ ν : Φ.toDGSymmetricMonoidalFunctor.obj (tensorObj X Y) ⟶
        tensorObj (Φ.toDGSymmetricMonoidalFunctor.obj X) (Φ.toDGSymmetricMonoidalFunctor.obj Y),
      Homologous (Φ.toDGSymmetricMonoidalFunctor.μ X Y ≫ ν) (𝟙 _) ∧
        Homologous (ν ≫ Φ.toDGSymmetricMonoidalFunctor.μ X Y) (𝟙 _) :=
  exists_inverse_of_isHSplit Φ.isHSplit X Y

end CategoryTheory.TCFTSanity

end
