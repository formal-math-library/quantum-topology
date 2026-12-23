/-
Correlators of an algebra with the comultiplication and the counit rescaled.
-/
import Canon.DefectTQFT.FRS.Correlator
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CouponLinearity
import Canon.TensorCat.FRS.SpecialFrobenius

/-!
# Rescaled Frobenius algebras

For a unit `a` a Frobenius structure gives one with the same monoid, comultiplication `a⁻¹ Δ`
and counit `a ε`.  A network of the first is one of the second once every coupon is multiplied by
the factor of its kind, and the vector of a filling is multiplied by the product of the factors.

## Main definitions

* `DefectTQFT.FRS.rescaleFrobenius i a`: the rescaled Frobenius structure.
* `DefectTQFT.FRS.Network.rescale N a`: the network with the coupons multiplied.

## Main results

* `DefectTQFT.FRS.fillingVector_withWeights`: the vector of a filling with all coupons multiplied.
* `DefectTQFT.FRS.exists_smul_isCorrelator_rescale`: correlators go to multiples of correlators.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj Set DGGPR RibbonGraphB
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

section Arrow

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- Equal arrows have equal multiples. -/
theorem arrow_mk_smul {P Q P' Q' : C} {f : P ⟶ Q} {g : P' ⟶ Q'} (r : k)
    (e : Arrow.mk f = Arrow.mk g) : Arrow.mk (r • f) = Arrow.mk (r • g) := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 e
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h
  rw [h]

end Arrow

section Structure

variable {k : Type w} [CommSemiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The Frobenius structure with the same monoid, the comultiplication divided and the counit
multiplied by a unit. -/
@[instance_reducible]
def rescaleFrobenius {A : C} (i : FrobeniusObj A) (a : kˣ) : FrobeniusObj A where
  toMonObj := i.toMonObj
  toComonObj :=
    { comul := ((a⁻¹ : kˣ) : k) • Δ[A]
      counit := (a : k) • ε[A]
      counit_comul := by simp [smul_smul]
      comul_counit := by simp [smul_smul]
      comul_assoc := by simp [smul_smul] }
  mul_comul := by
    show μ[A] ≫ (((a⁻¹ : kˣ) : k) • Δ[A]) = _
    rw [Linear.comp_smul, i.mul_comul]
    simp
  mul_comul' := by
    show μ[A] ≫ (((a⁻¹ : kˣ) : k) • Δ[A]) = _
    rw [Linear.comp_smul, i.mul_comul']
    simp

end Structure

section Symmetric

open TensorCat

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C]

/-- A multiple of a symmetric form is symmetric. -/
theorem isSymmetricAlgebra_smul {θ : 𝟭 C ≅ 𝟭 C} {A : C} [MonObj A] {ε' : A ⟶ 𝟙_ C}
    (h : TensorCat.IsSymmetricAlgebra A θ ε') (r : k) :
    TensorCat.IsSymmetricAlgebra A θ (r • ε') := by
  unfold TensorCat.IsSymmetricAlgebra pairingMapRight pairingMapLeft at h ⊢
  simp only [Linear.comp_smul, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, h]

end Symmetric

section Networks

variable {k : Type w} [CommSemiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} {i : FrobeniusObj A} {X : WorldSheet k A}

namespace CouponKind

/-- A kind of coupon for the rescaled structure. -/
def rescale (a : kˣ) : CouponKind X → (letI := rescaleFrobenius i a; CouponKind X)
  | .vertex =>
    letI := rescaleFrobenius i a
    .vertex
  | .edge =>
    letI := rescaleFrobenius i a
    .edge
  | .pair b =>
    letI := rescaleFrobenius i a
    .pair b
  | .bulkField b =>
    letI := rescaleFrobenius i a
    .bulkField b
  | .boundaryVertex x =>
    letI := rescaleFrobenius i a
    .boundaryVertex x
  | .boundaryField b =>
    letI := rescaleFrobenius i a
    .boundaryField b

/-- The factor of a kind of coupon: its morphism has the factor once for each `ε` and inversely
for each `Δ` in it. -/
def factor (a : kˣ) : CouponKind X → kˣ
  | .vertex => a⁻¹ * a⁻¹
  | .edge => a
  | .pair _ => a⁻¹
  | .bulkField _ => 1
  | .boundaryVertex _ => a⁻¹
  | .boundaryField _ => 1

variable (a : kˣ)

omit [RightRigidCategory C] in
theorem rescale_injective :
    Function.Injective (rescale a : CouponKind X → _) := by
  intro κ κ' h
  cases κ <;> cases κ' <;> cases h <;> rfl

omit [RightRigidCategory C] in
theorem bottom_rescale (κ : CouponKind X) :
    (letI := rescaleFrobenius i a; (κ.rescale a).bottom) = κ.bottom := by
  cases κ <;> rfl

omit [RightRigidCategory C] in
theorem top_rescale (κ : CouponKind X) :
    (letI := rescaleFrobenius i a; (κ.rescale a).top) = κ.top := by
  cases κ <;> rfl

omit [RightRigidCategory C] in
/-- The morphism of a kind is multiplied by its factor. -/
theorem morphism_rescale (κ : CouponKind X) :
    (letI := rescaleFrobenius i a; (κ.rescale a).morphism) =
      Arrow.mk ((κ.factor a : k) • κ.morphism.hom) := by
  cases κ with
  | vertex =>
    refine congrArg Arrow.mk ?_
    show (η[A] ≫ (((a⁻¹ : kˣ) : k) • Δ[A])) ≫ A ◁ (((a⁻¹ : kˣ) : k) • Δ[A]) =
      ((a⁻¹ * a⁻¹ : kˣ) : k) • ((η[A] ≫ Δ[A]) ≫ A ◁ Δ[A])
    simp [smul_smul]
  | edge =>
    refine congrArg Arrow.mk ?_
    show μ[A] ≫ ((a : k) • ε[A]) = (a : k) • (μ[A] ≫ ε[A])
    exact Linear.comp_smul ..
  | pair b =>
    refine congrArg Arrow.mk ?_
    show η[A] ≫ (((a⁻¹ : kˣ) : k) • Δ[A]) = ((a⁻¹ : kˣ) : k) • (η[A] ≫ Δ[A])
    exact Linear.comp_smul ..
  | bulkField b =>
    refine congrArg Arrow.mk ?_
    show (α_ (X.bulkLeft b) A (X.bulkRight b)).inv ≫ X.bulkField b =
      ((1 : kˣ) : k) • ((α_ (X.bulkLeft b) A (X.bulkRight b)).inv ≫ X.bulkField b)
    rw [Units.val_one, one_smul]
  | boundaryVertex x =>
    refine congrArg Arrow.mk ?_
    show @boundaryVertexMorphism C _ _ A (rescaleFrobenius i a) (X.segmentLabel x).X _ =
      ((a⁻¹ : kˣ) : k) • boundaryVertexMorphism A (X.segmentLabel x).X
    have hp : @pairMorphism C _ _ A (rescaleFrobenius i a) =
        ((a⁻¹ : kˣ) : k) • pairMorphism A :=
      Linear.comp_smul (X := 𝟙_ C) (Y := A) (Z := A ⊗ A) η[A] _ Δ[A]
    simp only [boundaryVertexMorphism]
    rw [hp]
    simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
  | boundaryField b =>
    refine congrArg Arrow.mk ?_
    show X.bdryField b = ((1 : kˣ) : k) • X.bdryField b
    rw [Units.val_one, one_smul]

end CouponKind

namespace Network

variable (N : Network X) (a : kˣ)

/-- The network with every coupon multiplied by the factor of its kind. -/
def rescale : letI := rescaleFrobenius i a; Network X :=
  @Network.mk k _ C _ _ _ _ _ _ _ _ A (rescaleFrobenius i a) X N.graph
    ⟨N.colouring.ribbon, fun c => ((N.kind c).factor a : k) • N.colouring.coupon c⟩
    (fun c => (N.kind c).rescale a) N.strand N.framing N.plaque N.dir_eq N.annular_eq
    N.strand_contMDiffOn N.framing_continuousOn N.framing_independent N.plaque_contMDiffOn
    N.plaque_interior N.plaque_positive N.plaque_injective N.strand_injective N.strand_plaque
    N.legs_attached

theorem kind_rescale (c : Fin N.graph.coupons) :
    (letI := rescaleFrobenius i a; (N.rescale a).kind c) = (N.kind c).rescale a :=
  rfl

theorem kind_rescale_iff {c : Fin N.graph.coupons} (κ : CouponKind X) :
    (letI := rescaleFrobenius i a; (N.rescale a).kind c) = κ.rescale a ↔ N.kind c = κ :=
  (CouponKind.rescale_injective a).eq_iff

theorem boundaryKind_rescale_iff (c : Fin N.graph.coupons) :
    (letI := rescaleFrobenius i a; (∃ y, (N.rescale a).kind c = .boundaryVertex y) ∨
        ∃ b, (N.rescale a).kind c = .boundaryField b) ↔
      (∃ y, N.kind c = .boundaryVertex y) ∨ ∃ b, N.kind c = .boundaryField b :=
  or_congr (exists_congr fun y => kind_rescale_iff N a (.boundaryVertex y))
    (exists_congr fun b => kind_rescale_iff N a (.boundaryField b))

theorem endsAtEdge_rescale_iff (r : Fin N.graph.ribbons) :
    (letI := rescaleFrobenius i a; (N.rescale a).EndsAtEdge r) ↔ N.EndsAtEdge r :=
  exists_congr fun _ => and_congr_left fun _ => kind_rescale_iff N a .edge

theorem endsAtBulk_rescale_iff (p : X.Bulk) (r : Fin N.graph.ribbons) :
    (letI := rescaleFrobenius i a; (N.rescale a).EndsAtBulk p r) ↔ N.EndsAtBulk p r :=
  exists_congr fun _ => and_congr_left fun _ => kind_rescale_iff N a (.bulkField p)

theorem endsAsModule_rescale_iff (r : Fin N.graph.ribbons) :
    (letI := rescaleFrobenius i a; (N.rescale a).EndsAsModule r) ↔ N.EndsAsModule r :=
  exists_congr fun c => and_congr_left fun _ => boundaryKind_rescale_iff N a c

theorem isVertical_rescale_iff (p : X.Bulk) (above : Bool) (r : Fin N.graph.ribbons) :
    (letI := rescaleFrobenius i a; (N.rescale a).IsVertical p above r) ↔ N.IsVertical p above r :=
  exists_congr fun _ => and_congr_left fun _ => kind_rescale_iff N a (.bulkField p)

theorem isPlanar_rescale_iff (r : Fin N.graph.ribbons) :
    (letI := rescaleFrobenius i a; (N.rescale a).IsPlanar r) ↔ N.IsPlanar r :=
  forall_congr' fun p => forall_congr' fun s => not_congr (isVertical_rescale_iff N a p s r)

theorem isBoundaryLeg_rescale_iff (b : X.Bdry) (r : Fin N.graph.ribbons) :
    (letI := rescaleFrobenius i a; (N.rescale a).IsBoundaryLeg b r) ↔ N.IsBoundaryLeg b r :=
  exists_congr fun _ => and_congr_left fun _ => kind_rescale_iff N a (.boundaryField b)

theorem shadow_rescale : (letI := rescaleFrobenius i a; (N.rescale a).shadow) = N.shadow :=
  congrArg (_ ∪ ·) (iUnion_congr fun r =>
    iUnion_congr_Prop (isPlanar_rescale_iff N a r) fun _ => rfl)

theorem isOnBoundaryLine_rescale_iff (x : X.carrier) :
    (letI := rescaleFrobenius i a; (N.rescale a).IsOnBoundaryLine x) ↔ N.IsOnBoundaryLine x :=
  or_congr (exists_congr fun r => and_congr_left fun _ => endsAsModule_rescale_iff N a r)
    (exists_congr fun c => and_congr_left fun _ => boundaryKind_rescale_iff N a c)

theorem hasTarget_rescale {c : Fin N.graph.coupons} {j : ℕ} {r : Fin N.graph.ribbons}
    (h : N.HasTarget c j r) : letI := rescaleFrobenius i a; (N.rescale a).HasTarget c j r := by
  have hk' := kind_rescale N a c
  cases hk : N.kind c <;> rcases j with _ | _ | j <;>
    simp only [HasTarget, hk', hk, CouponKind.rescale] at h ⊢ <;>
    first
      | exact (endsAtEdge_rescale_iff N a r).2 h
      | exact (endsAtBulk_rescale_iff N a _ r).2 h
      | exact (endsAsModule_rescale_iff N a r).2 h

/-- The rescaled network is assembled by the rules. -/
theorem isAssembled_rescale (hN : N.IsAssembled) :
    letI := rescaleFrobenius i a; (N.rescale a).IsAssembled := by
  obtain ⟨hs, hf, hp, hb, ht, hfree⟩ := hN
  refine ⟨fun c => ?_,
    fun b => (existsUnique_congr fun _ => kind_rescale_iff N a (.bulkField b)).2 (hf b),
    fun b => (existsUnique_congr fun _ => kind_rescale_iff N a (.pair b)).2 (hp b),
    fun b => (existsUnique_congr fun _ => kind_rescale_iff N a (.boundaryField b)).2 (hb b),
    fun c j r h => hasTarget_rescale N a (ht c j r h), fun r e => (hfree r e).trans ?_⟩
  · obtain ⟨bot, top, hl, hbot, htop, hm⟩ := hs c
    exact ⟨bot, top, hl, hbot.trans ((N.kind c).bottom_rescale a).symm,
      htop.trans ((N.kind c).top_rescale a).symm,
      (arrow_mk_smul _ (hm.trans (Arrow.mk_eq _).symm)).trans
        ((N.kind c).morphism_rescale a).symm⟩
  · exact and_congr_right fun _ => or_congr
      (exists_congr fun p => exists_congr fun s => (isVertical_rescale_iff N a p s r).symm)
      (exists_congr fun b => (isBoundaryLeg_rescale_iff N a b r).symm)

/-- The rescaled network is placed as the network. -/
theorem isPlacedIn_rescale {h : X.carrier → ℝ} (hN : N.IsPlacedIn h) :
    letI := rescaleFrobenius i a; (N.rescale a).IsPlacedIn h := by
  obtain ⟨h1, h2, h3, Φ, O, hd, h4⟩ := hN
  refine ⟨fun r hr => h1 r ((isPlanar_rescale_iff N a r).1 hr),
    fun r hr hb => h2 r ((isPlanar_rescale_iff N a r).1 hr)
      fun b hl => hb b ((isBoundaryLeg_rescale_iff N a b r).2 hl),
    fun b r hl => h3 b r ((isBoundaryLeg_rescale_iff N a b r).1 hl), Φ, O, hd, fun p => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h4 p
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8,
    fun c hc => a9 c ((kind_rescale_iff N a (.bulkField p)).1 hc),
    fun s r hr => a10 s r ((isVertical_rescale_iff N a p s r).1 hr)⟩

/-- The rescaled network has the cell decomposition of the network. -/
theorem hasCellDecomposition_rescale (hN : N.HasCellDecomposition) :
    letI := rescaleFrobenius i a; (N.rescale a).HasCellDecomposition := by
  obtain ⟨d, π, hc, ⟨s1, s2, s3, s4, s5⟩, hf⟩ := hN
  refine ⟨d, π, hc, ⟨fun x hx => (isOnBoundaryLine_rescale_iff N a x).2 (s1 x hx),
    fun r hr => s2 r ((endsAsModule_rescale_iff N a r).1 hr), fun c hk => ?_, fun b x hx => ?_,
    fun x hx => ?_⟩, ?_⟩
  · obtain ⟨x₀, hx₀, hcr, hy⟩ := s3 c ((boundaryKind_rescale_iff N a c).1 hk)
    exact ⟨x₀, hx₀, hcr,
      fun y hy' => hy y ((kind_rescale_iff N a (.boundaryVertex y)).1 hy')⟩
  · exact (s4 b x hx).imp (Exists.imp fun r => And.imp_left (isBoundaryLeg_rescale_iff N a b r).2)
      (Exists.imp fun c => And.imp_left (kind_rescale_iff N a (.boundaryField b)).2)
  · rw [shadow_rescale N a] at hx
    exact (s5 x hx).imp (isOnBoundaryLine_rescale_iff N a x).2
      (Exists.imp fun b => Exists.imp fun r =>
        And.imp_left (isBoundaryLeg_rescale_iff N a b r).2)
  · rw [shadow_rescale N a]
    exact hf

/-- The rescaled network is made by the prescription. -/
theorem isFRS_rescale {D : Double X} (hN : N.IsFRS D) :
    letI := rescaleFrobenius i a; (N.rescale a).IsFRS D :=
  ⟨isAssembled_rescale N a hN.1, isPlacedIn_rescale N a hN.2.1,
    hasCellDecomposition_rescale N a hN.2.2⟩

end Network

end Networks

section Weights

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] {S S' : DecoratedSurface C}

/-- The cobordism with the colour of every coupon multiplied by a scalar. -/
def cobordismWithWeights (M : DecoratedCobordism S S')
    (r : Fin M.graph.diagram.graph.coupons → k) : DecoratedCobordism S S' :=
  { M with
    graph := { M.graph with
      diagram := { M.graph.diagram with
        colouring := ⟨M.graph.diagram.colouring.ribbon,
          fun c => r c • M.graph.diagram.colouring.coupon c⟩ } } }

end Weights

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)

open RT

/-- **The vector of a filling with all coupons multiplied.** -/
theorem fillingVector_withWeights {S : DecoratedSurface C}
    (M : DecoratedCobordism DecoratedSurface.empty S)
    (r : Fin M.graph.diagram.graph.coupons → k) :
    fillingVector Z.map Z.unit (cobordismWithWeights M r) =
      (∏ c, r c) • fillingVector Z.map Z.unit M := by
  classical
  suffices key : ∀ s : Finset (Fin M.graph.diagram.graph.coupons),
      fillingVector Z.map Z.unit
          (cobordismWithWeights M fun c => if c ∈ s then r c else 1) =
        (∏ c ∈ s, r c) • fillingVector Z.map Z.unit M by
    simpa using key Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, if_false, Finset.prod_empty, one_smul]
    refine congrArg (fillingVector Z.map Z.unit) ?_
    simp only [cobordismWithWeights, one_smul]
  | @insert c₀ s hc₀ ih =>
    let M₀ := cobordismWithWeights M fun c => if c ∈ s then r c else 1
    have h₀ : cobordismWithCoupon M₀ c₀ (M.graph.diagram.colouring.coupon c₀) = M₀ := by
      simp only [M₀, cobordismWithCoupon, graphWithCoupon, withCoupon, cobordismWithWeights]
      congr
      funext c
      by_cases h : c = c₀
      · subst h; simp [hc₀]
      · simp [h]
    have h₁ : cobordismWithCoupon M₀ c₀ (r c₀ • M.graph.diagram.colouring.coupon c₀) =
        cobordismWithWeights M fun c => if c ∈ insert c₀ s then r c else 1 := by
      simp only [M₀, cobordismWithCoupon, graphWithCoupon, withCoupon, cobordismWithWeights]
      congr
      funext c
      by_cases h : c = c₀
      · subst h; simp
      · simp [h]
    have key := sum_smul_vector_withCoupon_eq_zero Z M₀ c₀
      (f := ![r c₀ • M.graph.diagram.colouring.coupon c₀, M.graph.diagram.colouring.coupon c₀])
      (t := ![(1 : k), -r c₀]) (by
        rw [Fin.sum_univ_two]
        show (1 : k) • (r c₀ • M.graph.diagram.colouring.coupon c₀) +
          (-r c₀) • M.graph.diagram.colouring.coupon c₀ = 0
        rw [one_smul, neg_smul, add_neg_cancel])
    simp only [Fin.sum_univ_two] at key
    change (1 : k) • fillingVector Z.map Z.unit (cobordismWithCoupon M₀ c₀
          (r c₀ • M.graph.diagram.colouring.coupon c₀)) +
      (-r c₀) • fillingVector Z.map Z.unit (cobordismWithCoupon M₀ c₀
          (M.graph.diagram.colouring.coupon c₀)) = 0 at key
    rw [one_smul, neg_smul] at key
    rw [h₀, h₁, ← sub_eq_add_neg, sub_eq_zero] at key
    rw [key, ih, smul_smul, Finset.prod_insert hc₀]

/-- **A correlator is a non-zero multiple of one of the rescaled algebra.** -/
theorem exists_smul_isCorrelator_rescale {A : C} [i : FrobeniusObj A] (a : kˣ)
    {X : WorldSheet k A} {D : Double X} {x : Z.obj D.surface} (hx : IsCorrelator Z D x) :
    ∃ s : k, s ≠ 0 ∧
      @IsCorrelator k _ C _ _ _ _ _ _ _ _ A (rescaleFrobenius i a) X θ d Z D (s • x) := by
  obtain ⟨M, ⟨hw, e, N, he, hN, h1, h2⟩, rfl⟩ := hx
  have hmem : ∀ c : Fin M.graph.diagram.graph.coupons,
      (M.graph.chart (nhd_nonempty M.graph c) ∘
          unitSquare.domRestrict (M.graph.diagram.plaque c),
        Arrow.mk (M.graph.diagram.colouring.coupon c)) ∈ M.graph.figure.2 := fun c =>
    (M.graph.mem_figure_snd_iff _).2
      ⟨nhd_nonempty M.graph c, _, ⟨c, rfl⟩, rfl, IsSameCoupon.refl _⟩
  choose σ hσ hσs using fun c => h2.subset (mem_image_of_mem _ (hmem c))
  let r : Fin M.graph.diagram.graph.coupons → k := fun c => ((N.kind (σ c)).factor a : k)
  have hcol : ∀ c, Arrow.mk (r c • M.graph.diagram.colouring.coupon c) =
      Arrow.mk (r c • N.colouring.coupon (σ c)) := fun c => arrow_mk_smul _ (hσ c)
  refine ⟨∏ c, r c, Finset.prod_ne_zero_iff.2 fun c _ => Units.ne_zero _,
    cobordismWithWeights M r, ?_, fillingVector_withWeights Z M r⟩
  refine ⟨hw, e, N.rescale a, ?_, N.isFRS_rescale a hN, ?_, ?_⟩
  · exact ⟨he.contMDiff, he.injective, he.preserves, he.range_eq, he.outEnd⟩
  · show _ '' (cobordismWithWeights M r).graph.figure.1 = _
    have hfst : (cobordismWithWeights M r).graph.figure.1 = M.graph.figure.1 := by
      ext z
      exact ((cobordismWithWeights M r).graph.mem_figure_fst_iff z).trans
        (M.graph.mem_figure_fst_iff z).symm
    rw [hfst]
    exact h1
  ext ⟨g, b⟩
  constructor
  · rintro ⟨z, hz, heq⟩
    obtain ⟨hne, _, ⟨c, rfl⟩, harr, hs⟩ :=
      ((cobordismWithWeights M r).graph.mem_figure_snd_iff z).1 hz
    obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 heq
    exact ⟨σ c, harr.trans (hcol c), (hσs c).trans (IsSameCoupon.comp_left hs e)⟩
  · rintro ⟨c', hb, hg⟩
    obtain ⟨z, hz, heq⟩ := h2.superset
      (show (g, Arrow.mk (N.colouring.coupon c')) ∈ N.couponFigure from ⟨c', rfl, hg⟩)
    obtain ⟨hne, _, ⟨c, rfl⟩, harr, hs⟩ := (M.graph.mem_figure_snd_iff z).1 hz
    obtain ⟨hzg, hzb⟩ := Prod.mk_inj.1 heq
    have hrange : range (fun q : unitSquare => (N.plaque (σ c) (q : ℝ × ℝ), (0 : ℝ))) =
        range (fun q : unitSquare => (N.plaque c' (q : ℝ × ℝ), (0 : ℝ))) :=
      ((hσs c).trans (IsSameCoupon.comp_left hs e)).range_eq.symm.trans ((congrArg range hzg).trans hg.range_eq)
    have hσc : σ c = c' := by
      obtain ⟨q, hq⟩ := hrange.subset
        (mem_range_self (⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩ : unitSquare))
      exact (N.plaque_injective c' (σ c) _ q.2 _
        ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩ (congrArg Prod.fst hq)).1.symm
    refine ⟨(z.1, Arrow.mk (r c • M.graph.diagram.colouring.coupon c)),
      ((cobordismWithWeights M r).graph.mem_figure_snd_iff _).2
        ⟨hne, _, ⟨c, rfl⟩, rfl, hs⟩, Prod.ext hzg ?_⟩
    refine (hcol c).trans ?_
    subst hσc
    exact hb.symm

end DefectTQFT.FRS

end
