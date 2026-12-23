/-
The values of plane networks of lines of a Δ-separable Frobenius algebra.
-/
import Canon.DefectTQFT.Orbifold.DualGraph.Ribbonisation
import Canon.Lemmas.RibbonDiagram.Eval

/-!
# The value of a network

A plane network of `A`-lines from one line to one line has the value of a single line: the products
and coproducts of a Δ-separable Frobenius algebra cancel.  So the discs of a foam can be removed,
with their points moved to the lines.

## Main results

* `DefectTQFT.eval_of_isNetwork`: a network with `n` points `γ` has the value `γ ^ n`.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj

noncomputable section

universe w v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C}

section Central

variable [FrobeniusObj A] {f : A ⟶ A}

/-- A central endomorphism passes the coproduct on the left. -/
theorem IsCentralEnd.comul_left (hf : IsCentralEnd f) : Δ[A] ≫ f ▷ A = f ≫ Δ[A] := by
  have h : (λ_ A).inv ≫ (η[A] ≫ f) ▷ A ≫ μ[A] = f := by
    rw [comp_whiskerRight, Category.assoc, ← hf.mul_right, MonObj.one_mul_assoc,
      Iso.inv_hom_id_assoc]
  calc
    _ = Δ[A] ≫ ((λ_ A).inv ≫ (η[A] ≫ f) ▷ A ≫ μ[A]) ▷ A := by rw [h]
    _ = (λ_ A).inv ≫ (𝟙_ C ◁ Δ[A] ≫ (η[A] ≫ f) ▷ (A ⊗ A)) ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
      monoidal
    _ = (λ_ A).inv ≫ (η[A] ≫ f) ▷ A ≫ μ[A] ≫ Δ[A] := by
      rw [whisker_exchange, FrobeniusObj.mul_comul']; simp only [Category.assoc]
    _ = _ := by rw [← reassoc_of% h]

/-- A central endomorphism passes the coproduct on the right. -/
theorem IsCentralEnd.comul_right (hf : IsCentralEnd f) : Δ[A] ≫ A ◁ f = f ≫ Δ[A] := by
  have h : (ρ_ A).inv ≫ A ◁ (η[A] ≫ f) ≫ μ[A] = f := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← hf.mul_left,
      MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]
  calc
    _ = Δ[A] ≫ A ◁ ((ρ_ A).inv ≫ A ◁ (η[A] ≫ f) ≫ μ[A]) := by rw [h]
    _ = (ρ_ A).inv ≫ (Δ[A] ▷ 𝟙_ C ≫ (A ⊗ A) ◁ (η[A] ≫ f)) ≫ (α_ A A A).hom ≫ A ◁ μ[A] := by
      monoidal
    _ = (ρ_ A).inv ≫ A ◁ (η[A] ≫ f) ≫ μ[A] ≫ Δ[A] := by
      rw [← whisker_exchange, FrobeniusObj.mul_comul]; simp only [Category.assoc]
    _ = _ := by rw [← reassoc_of% h]

end Central

section Splitting

variable [ComonObj A] {X Y Z : C}

/-- The iterated coproduct is associative. -/
theorem comul_tensorHom_associator (x : A ⟶ X) (y : A ⟶ Y) (z : A ⟶ Z) :
    (Δ[A] ≫ ((Δ[A] ≫ (x ⊗ₘ y)) ⊗ₘ z)) ≫ (α_ X Y Z).hom =
      Δ[A] ≫ (x ⊗ₘ (Δ[A] ≫ (y ⊗ₘ z))) := by
  have h₁ : ((Δ[A] ≫ (x ⊗ₘ y)) ⊗ₘ z) = Δ[A] ▷ A ≫ ((x ⊗ₘ y) ⊗ₘ z) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have h₂ : (x ⊗ₘ (Δ[A] ≫ (y ⊗ₘ z))) = A ◁ Δ[A] ≫ (x ⊗ₘ (y ⊗ₘ z)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  rw [h₁, h₂, Category.assoc, Category.assoc, associator_naturality, ComonObj.comul_assoc_assoc]

/-- A line that ends does not count in the iterated coproduct. -/
theorem comul_tensorHom_leftUnitor (y : A ⟶ Y) : (Δ[A] ≫ (ε[A] ⊗ₘ y)) ≫ (λ_ Y).hom = y := by
  rw [tensorHom_def, Category.assoc, Category.assoc, leftUnitor_naturality,
    ComonObj.counit_comul_assoc, Iso.inv_hom_id_assoc]

/-- A line that ends does not count in the iterated coproduct. -/
theorem comul_tensorHom_rightUnitor (x : A ⟶ X) : (Δ[A] ≫ (x ⊗ₘ ε[A])) ≫ (ρ_ X).hom = x := by
  rw [tensorHom_def', Category.assoc, Category.assoc, rightUnitor_naturality,
    ComonObj.comul_counit_assoc, Iso.inv_hom_id_assoc]

end Splitting

variable [RightRigidCategory C]

/-- The morphism `s` is the iterated coproduct of `A` to the row `X` of `A`-lines. -/
def IsSplitting [ComonObj A] : (X : FreeMonoidalCategory (C × Bool)) → (A ⟶ RibbonDiagramB.obj X) →
    Prop
  | .of z, s => (⟨z, s⟩ : Σ z : C × Bool, A ⟶ RibbonDiagramB.signedObj z) = ⟨(A, true), 𝟙 A⟩
  | .unit, s => s = ε[A]
  | .tensor X Y, s => ∃ (p : A ⟶ RibbonDiagramB.obj X) (q : A ⟶ RibbonDiagramB.obj Y),
    IsSplitting X p ∧ IsSplitting Y q ∧ s = Δ[A] ≫ (p ⊗ₘ q)

open RibbonDiagramB in
/-- Rebracketing a row keeps the iterated coproduct. -/
theorem IsSplitting.struct [ComonObj A] {X Y : FreeMonoidalCategory (C × Bool)} (h : X ⟶ Y)
    {s : A ⟶ obj X} (hs : IsSplitting X s) :
    IsSplitting Y (s ≫ (FreeMonoidalCategory.project signedObj).map h) := by
  induction h using FreeMonoidalCategory.Hom.inductionOn with
  | id X => exact (Category.comp_id s).symm ▸ hs
  | α_hom X Y Z =>
    obtain ⟨_, z, ⟨x, y, hx, hy, rfl⟩, hz, rfl⟩ := hs
    exact ⟨x, _, hx, ⟨y, z, hy, hz, rfl⟩, comul_tensorHom_associator x y z⟩
  | α_inv X Y Z =>
    obtain ⟨x, _, hx, ⟨y, z, hy, hz, rfl⟩, rfl⟩ := hs
    exact ⟨_, z, ⟨x, y, hx, hy, rfl⟩, hz,
      (Iso.comp_inv_eq (α_ (obj X) (obj Y) (obj Z))).2 (comul_tensorHom_associator x y z).symm⟩
  | l_hom X =>
    obtain ⟨_, y, rfl, hy, rfl⟩ := hs
    exact (comul_tensorHom_leftUnitor y).symm ▸ hy
  | l_inv X => exact ⟨_, s, rfl, hs, (Iso.comp_inv_eq _).2 (comul_tensorHom_leftUnitor s).symm⟩
  | ρ_hom X =>
    obtain ⟨x, _, hx, rfl, rfl⟩ := hs
    exact (comul_tensorHom_rightUnitor x).symm ▸ hx
  | ρ_inv X => exact ⟨s, _, hs, rfl, (Iso.comp_inv_eq _).2 (comul_tensorHom_rightUnitor s).symm⟩
  | comp f g hf hg =>
    exact (congrArg (IsSplitting _) ((Category.assoc _ _ _).trans
      (congrArg (s ≫ ·) (Functor.map_comp _ f g).symm))).mp (hg (hf hs))
  | whiskerLeft X f hf =>
    obtain ⟨p, q, hp, hq, rfl⟩ := hs
    refine ⟨p, _, hp, hf hq, ?_⟩
    rw [← id_tensorHom, project_map_tensorHom]
    refine (Category.assoc _ _ _).trans (congrArg (Δ[A] ≫ ·)
      ((tensorHom_comp_tensorHom _ _ _ _).trans ?_))
    exact congrArg (· ⊗ₘ _) (Category.comp_id p)
  | whiskerRight f Z hf =>
    obtain ⟨p, q, hp, hq, rfl⟩ := hs
    refine ⟨_, q, hf hp, hq, ?_⟩
    rw [← tensorHom_id, project_map_tensorHom]
    refine (Category.assoc _ _ _).trans (congrArg (Δ[A] ≫ ·)
      ((tensorHom_comp_tensorHom _ _ _ _).trans ?_))
    exact congrArg (_ ⊗ₘ ·) (Category.comp_id q)

variable [BraidedCategory C] [FrobeniusObj A] {γ : A ⟶ A}

open RibbonDiagramB in
/-- **A plane network keeps the iterated coproduct**, up to its points. -/
theorem exists_eval_eq (θ : 𝟭 C ≅ 𝟭 C) (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hγ : IsCentralEnd γ)
    {X Y : FreeMonoidalCategory (C × Bool)} {P : RibbonDiagramB C X Y} {n : ℕ}
    (hP : IsNetwork γ P n) : ∀ s : A ⟶ obj X, IsSplitting X s →
      ∃ s', IsSplitting Y s' ∧ s ≫ eval θ P = (End.of γ ^ n : End A) ≫ s' := by
  have hpow : ∀ i, IsCentralEnd (End.of γ ^ i : End A) := fun i => by
    induction i with
    | zero => exact ⟨by simp [End.one_def], by simp [End.one_def]⟩
    | succ i ih => exact pow_succ' (End.of γ) i ▸ ih.comp hγ
  have hadd : ∀ i j, (End.of γ ^ i : End A) ≫ (End.of γ ^ j : End A) = End.of γ ^ (i + j) :=
    fun i j => (pow_add (End.of γ) j i).symm.trans (congrArg _ (add_comm j i))
  have h1 {Z : C} (f : Z ⟶ A ⊗ A) : f ≫ (𝟙 A ⊗ₘ 𝟙 A) = f := by
    rw [id_tensorHom_id, Category.comp_id]
  refine hP (fun {X Y} P n => ∀ s : A ⟶ obj X, IsSplitting X s →
      ∃ s', IsSplitting Y s' ∧ s ≫ eval θ P = (End.of γ ^ n : End A) ≫ s')
    (fun h s hs => ⟨_, hs.struct h, (Category.id_comp _).symm⟩) (fun s hs => ?_)
    (fun s hs => ?_) (fun s hs => ?_) (fun {X Y Z f g i j} hf hg s hs => ?_)
    fun {X Y X' Y' f g i j} hf hg s hs => ?_
  · obtain rfl : s = 𝟙 A := by cases hs; rfl
    exact ⟨Δ[A], ⟨𝟙 A, 𝟙 A, rfl, rfl, (h1 _).symm⟩, rfl⟩
  · obtain ⟨x, y, hx, hy, rfl⟩ := hs
    obtain rfl : x = 𝟙 A := by cases hx; rfl
    obtain rfl : y = 𝟙 A := by cases hy; rfl
    exact ⟨𝟙 A, rfl, (congrArg (· ≫ μ[A]) (h1 Δ[A])).trans (hA.trans (Category.id_comp _).symm)⟩
  · obtain rfl : s = 𝟙 A := by cases hs; rfl
    exact ⟨𝟙 A, rfl, (Category.id_comp γ).trans
      ((pow_one (End.of γ)).symm.trans (Category.comp_id _).symm)⟩
  · obtain ⟨s', hs', h'⟩ := hf s hs
    obtain ⟨s'', hs'', h''⟩ := hg s' hs'
    refine ⟨s'', hs'', ?_⟩
    rw [← hadd, Category.assoc, ← h'', ← reassoc_of% h']
    rfl
  · obtain ⟨x, y, hx, hy, rfl⟩ := hs
    obtain ⟨x', hx', h'⟩ := hf x hx
    obtain ⟨y', hy', h''⟩ := hg y hy
    refine ⟨_, ⟨x', y', hx', hy', rfl⟩, ?_⟩
    calc
      _ = Δ[A] ≫ ((x ≫ eval θ f) ⊗ₘ (y ≫ eval θ g)) :=
        (Category.assoc _ _ _).trans (congrArg (Δ[A] ≫ ·) (tensorHom_comp_tensorHom _ _ _ _))
      _ = _ := by
        rw [h', h'', ← tensorHom_comp_tensorHom, ← hadd, MonoidalCategory.tensorHom_def]
        simp only [Category.assoc]
        rw [reassoc_of% (hpow i).comul_left, reassoc_of% (hpow j).comul_right]
        exact (Category.assoc _ _ _).symm

/-- **The value of a plane network** from one line to one line is that of its point. -/
theorem eval_of_isNetwork (θ : 𝟭 C ≅ 𝟭 C) (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hγ : IsCentralEnd γ)
    {N : RibbonDiagramB C (FreeMonoidalCategory.of (A, true)) (FreeMonoidalCategory.of (A, true))}
    (hN : IsNetwork γ N 1) : RibbonDiagramB.eval θ N = γ := by
  obtain ⟨s, hs, h⟩ := exists_eval_eq θ hA hγ hN (𝟙 A) rfl
  obtain rfl : s = 𝟙 A := by cases hs; rfl
  exact (Category.id_comp _).symm.trans (h.trans ((Category.comp_id _).trans (pow_one (End.of γ))))

section Right

variable {M : C} {r : M ⊗ A ⟶ M}

omit [RightRigidCategory C] [BraidedCategory C] in
/-- A central element between the coaction and the action from the right acts as itself. -/
theorem coRight_whiskerLeft_act (hA : Δ[A] ≫ μ[A] = 𝟙 A)
    (mul_r : M ◁ μ[A] ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r) (hγ : IsCentralEnd γ) :
    coRight r ≫ M ◁ γ ≫ r = actRightBy r γ := by
  simp only [coRight, Category.assoc]
  rw [← whisker_exchange_assoc]
  calc
    _ = 𝟙 M ⊗≫ M ◁ ((η[A] ≫ Δ[A]) ≫ A ◁ γ) ⊗≫ ((α_ M A A).inv ≫ r ▷ A ≫ r) := by monoidal
    _ = 𝟙 M ⊗≫ M ◁ ((η[A] ≫ Δ[A]) ≫ A ◁ γ ≫ μ[A]) ≫ r := by rw [← mul_r]; monoidal
    _ = _ := by
      rw [← hγ.mul_left, ← Category.assoc (η[A] ≫ Δ[A]), copairing_mul hA, actRightBy]
      monoidal

end Right

section Factors

variable {M : C}

omit [RightRigidCategory C] [FrobeniusObj A] in
/-- The two factors of an action of `A ⊗ A` from the right are actions. -/
theorem mul_actFactor [MonObj A] {r : M ⊗ (A ⊗ A) ⟶ M}
    (hr : M ◁ μ[A ⊗ A] ≫ r = (α_ M (A ⊗ A) (A ⊗ A)).inv ≫ r ▷ (A ⊗ A) ≫ r) :
    M ◁ μ[A] ≫ actFactorFst r = (α_ M A A).inv ≫ actFactorFst r ▷ A ≫ actFactorFst r ∧
      M ◁ μ[A] ≫ actFactorSnd r = (α_ M A A).inv ≫ actFactorSnd r ▷ A ≫ actFactorSnd r := by
  have key (j : A ⟶ A ⊗ A) (hj : μ[A] ≫ j = (j ⊗ₘ j) ≫ μ[A ⊗ A]) :
      M ◁ μ[A] ≫ M ◁ j ≫ r = (α_ M A A).inv ≫ (M ◁ j ≫ r) ▷ A ≫ M ◁ j ≫ r := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hj, MonoidalCategory.whiskerLeft_comp_assoc, hr]
    simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.tensorHom_def]
    rw [← whisker_exchange_assoc]
    monoidal
  have hι : IsMonHom η[A] := ⟨by simp [MonObj.one_def], by
    simp [MonObj.mul_def, MonoidalCategory.tensorHom_def, unitors_equal]⟩
  exact ⟨key _ (IsMonHom.mul_hom ((ρ_ A).inv ≫ A ◁ η[A])),
    key _ (IsMonHom.mul_hom ((λ_ A).inv ≫ η[A] ▷ A))⟩

end Factors

namespace SpecialOrbifoldDatum

open BordismB

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  (D : SpecialOrbifoldDatum k θ)

/-- The endomorphism of the label `L` of a line by which the endomorphism `γ` of `A` acts for one of
the three discs there: the one dual to the edge of the triangle `0 < 1 < 2` of the line without the
vertex `i`. -/
def actOnLine (L : D.LineLabel) (i : Fin 3) (γ : D.A ⟶ D.A) : L.1 ⟶ L.1 :=
  ![actRightBy (actFactorSnd L.2.actRight) γ, actLeftBy L.2.actLeft γ,
    actRightBy (actFactorFst L.2.actRight) γ] i

variable {X Y : ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} (t : BordismTriangulation W τ τ')
  (f : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 2)

/-- **Discs can be removed**: a line with networks on the discs there has the value of the line on
which the points of these discs act. -/
theorem exists_lineWithNetworks_eq {γ : t.toTriangulation.Simplex 1 → (D.A ⟶ D.A)}
    (hγ : ∀ e, IsCentralEnd (γ e))
    {N : t.toTriangulation.Simplex 1 → RibbonDiagramB C
      (FreeMonoidalCategory.of (D.A, true)) (FreeMonoidalCategory.of (D.A, true))}
    (hN : ∀ e, IsNetwork (γ e) (N e) 1) (L : D.LineLabel) (F : t.toTriangulation.Simplex 2) :
    ∃ E : RibbonDiagramB C (FreeMonoidalCategory.of (L.1, true))
        (FreeMonoidalCategory.of (L.1, true)),
      D.lineWithNetworks t f N L F = (RibbonDiagramB.id _).comp (E.comp (RibbonDiagramB.id _)) ∧
        let point (i : Fin 3) := if f (F.face i) = F then D.actOnLine L i (γ (F.face i)) else 𝟙 _
        RibbonDiagramB.eval θ E = point 0 ≫ point 1 ≫ point 2 := by
  refine ⟨_, rfl, ?_⟩
  have hv (e) := eval_of_isNetwork θ D.comul_mul (hγ e) (hN e)
  have hA := mul_actFactor L.2.actRight_mul
  refine congrArg₂ (· ≫ ·) ?_ (congrArg₂ (· ≫ ·) ?_ ?_) <;> beta_reduce <;> split_ifs <;> try rfl
  · refine (congrArg (fun x => coRight (A := D.A) (actFactorSnd L.2.actRight) ≫ (𝟙 L.1 ⊗ₘ x) ≫
      actFactorSnd L.2.actRight) (hv _)).trans ?_
    rw [id_tensorHom]
    exact coRight_whiskerLeft_act D.comul_mul hA.2 (hγ _)
  · refine (congrArg (fun x => coLeft (A := D.A) L.2.actLeft ≫ (x ⊗ₘ 𝟙 L.1) ≫ L.2.actLeft)
      (hv _)).trans ?_
    rw [tensorHom_id]
    exact coLeft_whiskerRight_act D.comul_mul L.2.mul_actLeft (hγ _)
  · refine (congrArg (fun x => coRight (A := D.A) (actFactorFst L.2.actRight) ≫ (𝟙 L.1 ⊗ₘ x) ≫
      actFactorFst L.2.actRight) (hv _)).trans ?_
    rw [id_tensorHom]
    exact coRight_whiskerLeft_act D.comul_mul hA.1 (hγ _)

end SpecialOrbifoldDatum

end DefectTQFT

end
