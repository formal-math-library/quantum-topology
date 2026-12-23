/-
Examples and values of the monoidal category of Moore and Tachikawa.
-/
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Bending
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.BraidingUnique
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Duality
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.MomentMap
import Canon.FurtherTheorems.MooreTachikawa.Category.Sanity
import Canon.FurtherTheorems.MooreTachikawa.Monoidal

/-!
# Tests of the symmetric monoidal category of Moore and Tachikawa

The points of a product of groups are the pairs of points, and the unit is the group with one point.
Morphisms are multiplied as varieties: each factor keeps its two groups, and the scaling acts on
both.  The structure isomorphisms regroup, forget and exchange the factors of a product of groups.
The exchange is the only braiding of the monoidal category.

The evaluation and the coevaluation are the cotangent bundle with both translations.  They satisfy
the zig-zag identities, and they move a group from one end of a morphism to the other.  The
evaluation of the trivial group is the unit isomorphism.  That of a finite group is the group itself
as a finite set, and no other finite set.  The trinion of `SL₂` with a cap is the coevaluation.
-/

namespace FurtherTheorems.MooreTachikawa.MonoidalTests

open CategoryTheory MonoidalCategory TensorProduct HopfAlgebra WithConv ComplexAlgebraicGroup
open HamiltonianWitness Correspondence HS CategoryTests

variable {G G' H H' K : HS}

section Objects

/-- The points of a product of groups are the pairs of points, multiplied in each component. -/
noncomputable def pointTensorObj (G H : HS) :
    WithConv (G ⊗ H).group.Point ≃* WithConv G.group.Point × WithConv H.group.Point where
  toFun p := (toConv (pointFst p.ofConv), toConv (pointSnd p.ofConv))
  invFun p := toConv (pointMk p.1.ofConv p.2.ofConv)
  left_inv _ := congrArg toConv (prodGroup_algHom_ext (prodGroupLift_fst _ _)
    (prodGroupLift_snd _ _))
  right_inv _ := Prod.ext (congrArg toConv (pointFst_pointMk _ _))
    (congrArg toConv (pointSnd_pointMk _ _))
  map_mul' _ _ := Prod.ext (congrArg toConv (AlgHom.convMul_comp_bialgHom_distrib _ _ _))
    (congrArg toConv (AlgHom.convMul_comp_bialgHom_distrib _ _ _))

/-- The unit is the group with one point. -/
theorem nonempty_functions_tensorUnit : Nonempty ((𝟙_ HS).group.functions ≃ₐ[ℂ] ℂ) :=
  ⟨AlgEquiv.refl⟩

end Objects

section Morphisms

/-- Morphisms are multiplied as varieties, each with its own two groups and with one scaling. -/
theorem homMk_tensorHom_homMk_eq_iff {X : Correspondence G.group H.group}
    {Y : Correspondence G'.group H'.group}
    {Z : Correspondence (G ⊗ G').group (H ⊗ H').group} : homMk X ⊗ₘ homMk Y = homMk Z ↔
      ∃ e : X.carrier ⊗[ℂ] Y.carrier ≃ₐ[ℂ] Z.carrier,
        (∀ a b c d, e (X.poisson.bracket a c ⊗ₜ (b * d) + (a * c) ⊗ₜ Y.poisson.bracket b d) =
          Z.poisson.bracket (e (a ⊗ₜ b)) (e (c ⊗ₜ d))) ∧
        (∀ (p : (G ⊗ G').group.Point) a b, e (X.source.act (pointFst p) a ⊗ₜ
          Y.source.act (pointSnd p) b) = Z.source.act p (e (a ⊗ₜ b))) ∧
        (∀ (q : (H ⊗ H').group.Point) a b, e (X.target.act (pointFst q) a ⊗ₜ
          Y.target.act (pointSnd q) b) = Z.target.act q (e (a ⊗ₜ b))) ∧
        ∀ t a b, e (X.scaling.act t a ⊗ₜ Y.scaling.act t b) = Z.scaling.act t (e (a ⊗ₜ b)) := by
  have := Z.isSymplectic.isReduced
  have := Z.isSymplectic.finiteType
  refine homMk_eq.trans (exists_congr fun e ↦ ?_)
  have hs (p a b) : (X.prod Y).source.act p (a ⊗ₜ b) =
      X.source.act (pointFst p) a ⊗ₜ Y.source.act (pointSnd p) b :=
    DFunLike.congr_fun (externalAction_act X.source Y.source p) (a ⊗ₜ b)
  have ht (p a b) : (X.prod Y).target.act p (a ⊗ₜ b) =
      X.target.act (pointFst p) a ⊗ₜ Y.target.act (pointSnd p) b :=
    DFunLike.congr_fun (externalAction_act X.target Y.target p) (a ⊗ₜ b)
  have hc (t a b) : (X.prod Y).scaling.act t (a ⊗ₜ b) = X.scaling.act t a ⊗ₜ Y.scaling.act t b :=
    DFunLike.congr_fun (Scaling.prod_act X.scaling Y.scaling t) (a ⊗ₜ b)
  have hb (a b c d) : (X.prod Y).poisson.bracket (a ⊗ₜ b) (c ⊗ₜ d) =
      X.poisson.bracket a c ⊗ₜ (b * d) + (a * c) ⊗ₜ Y.poisson.bracket b d :=
    PoissonAlgebra.tensorProductBracket_tmul _ _ _ _ _ _
  refine ⟨fun he ↦ ⟨fun a b c d ↦ (congrArg e (hb a b c d).symm).trans (he.bracket _ _),
    fun p a b ↦ (congrArg e (hs p a b).symm).trans (he.source_act p _),
    fun p a b ↦ (congrArg e (ht p a b).symm).trans (he.target_act p _),
    fun t a b ↦ (congrArg e (hc t a b).symm).trans (he.scaling_act t _)⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ?_⟩
  let ε : X.carrier ⊗[ℂ] Y.carrier ≃ₐ[ℂ] Z.carrier := e
  have hext {φ : X.carrier ⊗[ℂ] Y.carrier →ₐ[ℂ] X.carrier ⊗[ℂ] Y.carrier}
      {ψ : Z.carrier →ₐ[ℂ] Z.carrier} (h : ∀ a b, ε (φ (a ⊗ₜ b)) = ψ (ε (a ⊗ₜ b)))
      (u : X.carrier ⊗[ℂ] Y.carrier) : ε (φ u) = ψ (ε u) := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a b => exact h a b
  have hB (u v : X.carrier ⊗[ℂ] Y.carrier) :
      ε ((X.poisson.tensorProduct Y.poisson).bracket u v) = Z.poisson.bracket (ε u) (ε v) := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu']
    | tmul a b =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v v' hv hv' => simp only [map_add, hv, hv']
      | tmul c d => exact (congrArg e (hb a b c d)).trans (h₁ a b c d)
  have hS (p) := hext fun a b ↦ (congrArg e (hs p a b)).trans (h₂ p a b)
  have hT (p) := hext fun a b ↦ (congrArg e (ht p a b)).trans (h₃ p a b)
  have hC (t) := hext fun a b ↦ (congrArg e (hc t a b)).trans (h₄ t a b)
  exact ⟨hB, hS, hT, map_comoment_eq Z.isHolonomic hB hS hC (X.prod Y).scale_source_comoment
    Z.scale_source_comoment, map_comoment_eq Z.isHolonomic hB hT hC (X.prod Y).scale_target_comoment
    Z.scale_target_comoment, hC⟩

/-- The second factor of a product of groups acts on the second factor of a product of morphisms: if
it acts trivially there, it acts trivially on the product. -/
theorem source_act_eq_of_tensorHom_eq {X Y : Correspondence G.group G.group}
    {Z : Correspondence (G ⊗ G).group (G ⊗ G).group} (hZ : homMk X ⊗ₘ homMk Y = homMk Z)
    (hY : ∀ g b, Y.source.act g b = b) (g : G.group.Point) (z : Z.carrier) :
    Z.source.act (pointMk (unitPoint : G.group.Point) g) z = z := by
  obtain ⟨e, -, he, -, -⟩ := homMk_tensorHom_homMk_eq_iff.1 hZ
  obtain ⟨u, rfl⟩ := e.surjective z
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul a b =>
    refine (he (pointMk unitPoint g) a b).symm.trans (congrArg e (congrArg₂ (· ⊗ₜ ·) ?_ (hY _ b)))
    rw [pointFst_pointMk, HamiltonianAction.act_unitPoint]

/-- The correspondence `Y` is `X` with the point `f q` of its target read as `q`. -/
def IsReading {L M N : ComplexAlgebraicGroup} (X : Correspondence L M) (Y : Correspondence L N)
    (f : N.Point → M.Point) : Prop :=
  ∃ e : X.carrier ≃ₐ[ℂ] Y.carrier,
    (∀ a b, e (X.poisson.bracket a b) = Y.poisson.bracket (e a) (e b)) ∧
    (∀ g a, e (X.source.act g a) = Y.source.act g (e a)) ∧
    (∀ q a, e (X.target.act (f q) a) = Y.target.act q (e a)) ∧
    ∀ t a, e (X.scaling.act t a) = Y.scaling.act t (e a)

/-- A morphism followed by a homomorphism of groups. -/
theorem homMk_comp_ofHom_eq_iff {X : Correspondence G.group H.group}
    {Y : Correspondence G.group K.group} {φ : H.group.functions →ₐc[ℂ] K.group.functions} :
    homMk X ≫ ofHom φ = homMk Y ↔ IsReading X Y (pullPoint φ) := by
  have := Y.isSymplectic.isReduced
  have := Y.isSymplectic.finiteType
  rw [homMk_ofHom, homMk_eq]
  have hφ (q a) : (X.pullTarget φ).target.act q a = X.target.act (pullPoint φ q) a :=
    DFunLike.congr_fun (pullAction_act φ X.target q) a
  refine exists_congr fun e ↦ ⟨fun he ↦ ⟨he.bracket, he.source_act, fun q a ↦
    (congrArg e (hφ q a).symm).trans (he.target_act q a), he.scaling_act⟩, fun he ↦ ?_⟩
  have ht (q a) : e ((X.pullTarget φ).target.act q a) = Y.target.act q (e a) :=
    (congrArg e (hφ q a)).trans (he.2.2.1 q a)
  exact ⟨he.1, he.2.1, ht, map_comoment_eq Y.isHolonomic he.1 he.2.1 he.2.2.2
    X.scale_source_comoment Y.scale_source_comoment, map_comoment_eq Y.isHolonomic he.1 ht he.2.2.2
    (X.pullTarget φ).scale_target_comoment Y.scale_target_comoment, he.2.2.2⟩

/-- To compose with the symmetry is to exchange the two factors of the target. -/
theorem homMk_comp_braiding_eq_iff {X : Correspondence K.group (G ⊗ H).group}
    {Y : Correspondence K.group (H ⊗ G).group} : homMk X ≫ (β_ G H).hom = homMk Y ↔
      IsReading X Y fun q : (H ⊗ G).group.Point ↦ pointMk (pointSnd q) (pointFst q) := by
  refine homMk_comp_ofHom_eq_iff.trans (iff_of_eq (congrArg (IsReading X Y) (funext fun q ↦ ?_)))
  exact prodGroup_algHom_ext
    (fun f ↦ (congrArg q (prodComm_fst f)).trans
      (prodGroupLift_fst (pointSnd q) (pointFst q) f).symm)
    fun f ↦ (congrArg q (prodComm_snd f)).trans
      (prodGroupLift_snd (pointSnd q) (pointFst q) f).symm

/-- The exchange of the factors is the only braiding. -/
theorem braidedCategory_eq (b : BraidedCategory HS) :
    b = HS.symmetricCategory.toBraidedCategory := by
  have h : b.braiding = swap := funext₂ (braiding_eq_swap b)
  cases b
  cases h
  rfl

/-- To compose with the associativity isomorphism is to read `((g, h), k)` as `(g, (h, k))`. -/
theorem homMk_comp_associator_eq_iff {L : HS} {X : Correspondence L.group ((G ⊗ H) ⊗ K).group}
    {Y : Correspondence L.group (G ⊗ (H ⊗ K)).group} : homMk X ≫ (α_ G H K).hom = homMk Y ↔
      IsReading X Y fun q : (G ⊗ (H ⊗ K)).group.Point ↦
        pointMk (pointMk (pointFst q) (pointFst (pointSnd q))) (pointSnd (pointSnd q)) := by
  refine homMk_comp_ofHom_eq_iff.trans (iff_of_eq (congrArg (IsReading X Y) (funext fun q ↦ ?_)))
  refine prodGroup_algHom_ext (fun u ↦ DFunLike.congr_fun (prodGroup_algHom_ext
    (φ := pointFst (pullPoint (prodAssoc G.group H.group K.group).toBialgHom q))
    (ψ := pointFst (pointMk (pointMk (pointFst q) (pointFst (pointSnd q))) (pointSnd (pointSnd q))))
    (fun f ↦ ?_) fun f ↦ ?_) u) fun f ↦ ?_
  · exact (congrArg q (prodAssoc_fst_fst f)).trans (by
      rw [pointFst_pointMk]
      exact (prodGroupLift_fst (pointFst q) (pointFst (pointSnd q)) f).symm)
  · exact (congrArg q (prodAssoc_fst_snd f)).trans (by
      rw [pointFst_pointMk]
      exact (prodGroupLift_snd (pointFst q) (pointFst (pointSnd q)) f).symm)
  · exact (congrArg q (prodAssoc_snd f)).trans
      (prodGroupLift_snd (pointMk (pointFst q) (pointFst (pointSnd q)))
        (pointSnd (pointSnd q)) f).symm

/-- To compose with the unit isomorphism is to forget the point of the trivial group. -/
theorem homMk_comp_leftUnitor_eq_iff {X : Correspondence H.group (𝟙_ HS ⊗ G).group}
    {Y : Correspondence H.group G.group} : homMk X ≫ (λ_ G).hom = homMk Y ↔
      IsReading X Y fun q : G.group.Point ↦ pointMk unitPoint q := by
  refine homMk_comp_ofHom_eq_iff.trans (iff_of_eq (congrArg (IsReading X Y) (funext fun q ↦ ?_)))
  refine prodGroup_algHom_ext (fun f ↦ DFunLike.congr_fun (algHom_trivialGroup
    (pointFst (pullPoint (trivialProd G.group).toBialgHom q)) (pointFst (pointMk unitPoint q))) f)
    fun f ↦ ?_
  exact (congrArg q (trivialProd_snd f)).trans (prodGroupLift_snd unitPoint q f).symm

end Morphisms

section Duality

/-- Correspondences with both groups gathered at the source are isomorphic only if they were. -/
theorem isomorphic_toSource_iff {G H : ComplexAlgebraicGroup} {X Y : Correspondence G H} :
    X.toSource.Isomorphic Y.toSource ↔ X.Isomorphic Y := by
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun h ↦ isomorphic_iff.2 (X.toSource_toMoment.isomorphic
    ((isomorphic_iff.1 h).trans Y.toSource_toMoment) (fun _ ↦ rfl) fun _ ↦ rfl)⟩
  let ε : X.carrier ≃ₐ[ℂ] Y.carrier := e
  have hact (g : G.Point) (k : H.Point) (a : X.carrier) :
      ε (X.source.act g (X.target.act k a)) = Y.source.act g (Y.target.act k (ε a)) := by
    have h := he.source_act (pointMk g k) a
    have hX := prodAction_act X.source X.target X.commutingActions (pointMk g k) a
    have hY := prodAction_act Y.source Y.target Y.commutingActions (pointMk g k) (ε a)
    rw [pointFst_pointMk, pointSnd_pointMk] at hX hY
    exact (congrArg ε hX.symm).trans (h.trans hY)
  have hmom (ξ : G.LieAlg) (η : H.LieAlg) : ε (X.source.comoment ξ + X.target.comoment η) =
      Y.source.comoment ξ + Y.target.comoment η := by
    obtain ⟨ζ, hζ⟩ := surjective_lie (ξ, η)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hζ
    exact he.source_comoment ζ
  refine ⟨ε, he.bracket, fun g a ↦ ?_, fun k a ↦ ?_, fun ξ ↦ ?_, fun η ↦ ?_, he.scaling_act⟩
  · simpa only [HamiltonianAction.act_unitPoint] using hact g unitPoint a
  · simpa only [HamiltonianAction.act_unitPoint] using hact unitPoint k a
  · simpa only [map_zero, add_zero] using hmom ξ 0
  · simpa only [map_zero, zero_add] using hmom 0 η

/-- The evaluation is the cotangent bundle with both translations. -/
theorem evaluation_eq {C : Correspondence G.group G.group} (hC : C.IsCotangent) :
    evaluation G = homMk C.toSource :=
  homMk_eq.mpr (isomorphic_toSource_iff.2 ((isCotangent_cotangent G.group).isomorphic hC))

/-- The coevaluation is the cotangent bundle with both translations. -/
theorem coevaluation_eq {C : Correspondence G.group G.group} (hC : C.IsCotangent) :
    coevaluation G = homMk C.toTarget :=
  homMk_eq.mpr (isomorphic_iff.2 (((cotangent G.group).toTarget_toMoment).isomorphic
    ((isomorphic_iff.1 ((isCotangent_cotangent G.group).isomorphic hC)).trans C.toTarget_toMoment)
      (fun _ ↦ rfl) fun _ ↦ rfl))

/-- In the evaluation the point `(g, h)` moves the function `f` on the group to `x ↦ f (g⁻¹ x h)`.
The moment map has the value `ν (Ad_{x⁻¹} ξ) - ν η` at the pair `(ξ, η)` of tangent vectors. -/
theorem exists_cotangentFunctions_of_evaluation_eq {X : Correspondence (G ⊗ G).group (𝟙_ HS).group}
    (hX : evaluation G = homMk X) : ∃ e : G.group.CotangentFunctions ≃ₐ[ℂ] X.carrier,
      (∀ (p : (G ⊗ G).group.Point) f, X.source.act p (e (baseFunction f)) =
        e (baseFunction (leftShift (pointInv (pointFst p)) (rightShift (pointSnd p) f)))) ∧
      ∀ (x : G.group.Point) (ζ : (G ⊗ G).group.LieAlg),
        restrictFibre x (e.symm (X.source.comoment ζ)) = SymmetricAlgebra.ι ℂ G.group.LieAlg
          (PointDerivation.adjoint (pointInv x) (PointDerivation.map (fst _ _) ζ) -
            PointDerivation.map (snd _ _) ζ) := by
  let C := cotangent G.group
  obtain ⟨e, he⟩ : C.IsCotangent := isCotangent_cotangent G.group
  obtain ⟨ε, hε⟩ := homMk_eq.mp hX
  let δ : C.carrier ≃ₐ[ℂ] X.carrier := ε
  refine ⟨e.trans δ, fun p f ↦ ?_, fun x ζ ↦ ?_⟩
  · refine (hε.source_act p (e (baseFunction f))).symm.trans (congrArg δ ?_)
    refine (prodAction_act C.source C.target C.commutingActions p _).trans ?_
    rw [he.target_base, he.source_base]
    rfl
  · have h : δ.symm (X.source.comoment ζ) = C.source.comoment (PointDerivation.map (fst _ _) ζ) +
        C.target.comoment (PointDerivation.map (snd _ _) ζ) :=
      δ.symm_apply_eq.2 (hε.source_comoment ζ).symm
    refine (congrArg (fun a ↦ restrictFibre x (e.symm a)) h).trans ?_
    rw [map_add, map_add, he.source_comoment, he.target_comoment, map_neg, e.symm_apply_apply,
      map_neg, map_sub, ← sub_eq_add_neg]
    refine congrArg (_ - ·) ?_
    simp [restrictFibre]

/-- The evaluation is a symmetric pairing. -/
theorem braiding_comp_evaluation (G : HS) : (β_ G G).hom ≫ evaluation G = evaluation G :=
  braiding_evaluation G

/-- Both zig-zag identities. -/
theorem zigzag (G : HS) :
    G ◁ coevaluation G ≫ (α_ G G G).inv ≫ evaluation G ▷ G = (ρ_ G).hom ≫ (λ_ G).inv ∧
      coevaluation G ▷ G ≫ (α_ G G G).hom ≫ G ◁ evaluation G = (λ_ G).hom ≫ (ρ_ G).inv :=
  ⟨coevaluation_evaluation G, evaluation_coevaluation G⟩

/-- The evaluation moves the target of a morphism to the source. -/
theorem whiskerRight_comp_evaluation (X : Correspondence G.group H.group) :
    (homMk X : G ⟶ H) ▷ H ≫ evaluation H = homMk X.toSource :=
  have hC := isCotangent_cotangent H.group
  homMk_comp_eq.mpr ((hC.isComposite_right X).toSource hC H.isReductive H.isReductive)

/-- The coevaluation moves the source of a morphism to the target. -/
theorem coevaluation_comp_whiskerLeft (X : Correspondence G.group H.group) :
    coevaluation G ≫ G ◁ (homMk X : G ⟶ H) = homMk X.toTarget :=
  have hC := isCotangent_cotangent G.group
  homMk_comp_eq.mpr ((hC.isComposite_left X).toTarget hC G.isReductive G.isReductive)

/-- For the trivial group the evaluation is the unit isomorphism. -/
theorem evaluation_tensorUnit : evaluation (𝟙_ HS) = (λ_ (𝟙_ HS)).hom := by
  have h {A : Type} [CommRing A] [Algebra ℂ A] (e : A ≃ₐ[ℂ] ℂ) :
      Function.Bijective (algebraMap ℂ A) :=
    (funext e.symm.commutes : ⇑e.symm ∘ algebraMap ℂ ℂ = algebraMap ℂ A) ▸ e.symm.bijective
  obtain ⟨e, -⟩ := isCotangent_cotangent trivialGroup
  obtain ⟨ε, -⟩ := homMk_eq.mp (HS.id_tensorHom_id (𝟙_ HS) (𝟙_ HS))
  let p := e.symm.trans cotangentTrivialGroup
  exact homMk_eq.mpr (isomorphic_of_bijective (h p) (h (ε.symm.trans
    ((Algebra.TensorProduct.congr p p).trans (Algebra.TensorProduct.lid ℂ ℂ)))))

/-- The trinion of `SL₂` with a cap is the coevaluation. -/
theorem coevaluation_slTwo : (homMk slTwoCap : 𝟙_ HS ⟶ slTwo) ≫
    (homMk slTwoTrinion : slTwo ⟶ slTwo ⊗ slTwo) = coevaluation slTwo :=
  slTwoCap_comp_slTwoTrinion

end Duality

section Finite

variable {Γ S : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ] [Finite S] {ρ σ : Γ →* Equiv.Perm S}
  {h : ∀ g k, Commute (ρ g) (σ k)}

/-- The evaluation of a finite group is the group as a finite set with both translations. -/
theorem evaluation_finite_eq_iff : evaluation (finite Γ) = homMk (ofSet ρ σ h).toSource ↔
    ∃ e : S ≃ Γ, (∀ g s, e (ρ g s) = g * e s) ∧ ∀ k s, e (σ k s) = e s * k⁻¹ := by
  rw [evaluation_eq (G := finite Γ) (isCotangent_regular Γ)]
  exact homMk_eq.trans (isomorphic_toSource_iff.trans isomorphic_ofSet_iff)

/-- The coevaluation of a finite group is the group as a finite set with both translations. -/
theorem coevaluation_finite (Γ : Type) [Group Γ] [Fintype Γ] [DecidableEq Γ] :
    coevaluation ⟨constantGroup Γ, isReductive_constantGroup Γ⟩ = homMk (regular Γ).toTarget :=
  coevaluation_eq (G := finite Γ) (isCotangent_regular Γ)

/-- The point is not the evaluation of a finite group with more than one element. -/
theorem evaluation_finite_ne [Nontrivial Γ] [Subsingleton S] :
    evaluation (finite Γ) ≠ homMk (ofSet ρ σ h).toSource := fun hS ↦
  let ⟨e, _⟩ := evaluation_finite_eq_iff.1 hS
  not_subsingleton Γ e.symm.subsingleton

/-- The two factors of the target of a product act on the two factors. -/
theorem prod_target_act {G G' H H' : ComplexAlgebraicGroup} (X : Correspondence G H)
    (Y : Correspondence G' H') (h : H.Point) (h' : H'.Point) :
    (X.prod Y).target.act (pointMk h h') =
      Algebra.TensorProduct.map (X.target.act h) (Y.target.act h') :=
  (externalAction_act _ _ _).trans (by rw [pointFst_pointMk, pointSnd_pointMk])

/-- The symmetry is not the identity, unless the group is trivial. -/
theorem braiding_finite_ne_id (Γ : Type) [Group Γ] [Fintype Γ] [DecidableEq Γ] [Nontrivial Γ] :
    (β_ (⟨constantGroup Γ, isReductive_constantGroup Γ⟩ : HS)
      ⟨constantGroup Γ, isReductive_constantGroup Γ⟩).hom ≠ 𝟙 _ := by
  intro hβ
  let P : Correspondence (constantGroup Γ) (constantGroup Γ) :=
    ofSet (S := Unit) 1 1 fun _ _ ↦ Commute.one_left _
  let X := (regular Γ).prod P
  obtain ⟨e, -, -, he, -⟩ := homMk_comp_braiding_eq_iff.1
    ((congrArg (homMk (G := finite Γ ⊗ finite Γ) (H := finite Γ ⊗ finite Γ) X ≫ ·) hβ).trans
      (Category.comp_id _))
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  have hP (p) : P.target.act p = AlgHom.id ℂ P.carrier := by
    obtain ⟨k, rfl⟩ := exists_constantPoint p
    exact AlgHom.ext fun f ↦ funext fun s ↦ permAction_act 1 k f s
  have h₁ (a : X.carrier) : X.target.act (pointMk (constantPoint g) (constantPoint 1)) a = a := by
    let q := pointMk (constantPoint (1 : Γ)) (constantPoint g)
    have hq : pointMk (pointSnd q) (pointFst q) = pointMk (constantPoint g) (constantPoint 1) :=
      congrArg₂ pointMk (pointSnd_pointMk _ _) (pointFst_pointMk _ _)
    refine e.injective ((congrArg (fun p ↦ e (X.target.act p a)) hq).symm.trans ((he q a).trans ?_))
    have h0 : (regular Γ).target.act (constantPoint 1) = AlgHom.id ℂ (regular Γ).carrier :=
      AlgHom.ext (HamiltonianAction.act_unitPoint _)
    have := prod_target_act (regular Γ) P (constantPoint 1) (constantPoint g)
    rw [h0, hP, Algebra.TensorProduct.map_id] at this
    exact DFunLike.congr_fun this (e a)
  let ρ : Γ →* Equiv.Perm Γ := (MulAction.toPermHom Γᵐᵒᵖ Γ).comp (MulEquiv.inv' Γ).toMonoidHom
  have h₂ : (ρ g)⁻¹ 1 = 1 := eq_of_forall_apply fun f ↦ by
    obtain ⟨x, hx, -⟩ := existsUnique_pairValue fun p : Γ × Unit ↦ f p.1
    have h₃ : pairValue ((1 : Γ), ()) (Algebra.TensorProduct.map
        ((permAction ρ).act (constantPoint g))
        ((permAction (1 : Γ →* Equiv.Perm Unit)).act (constantPoint 1)) x) = pairValue (1, ()) x :=
      congrArg (pairValue _) ((DFunLike.congr_fun (prod_target_act (regular Γ) P (constantPoint g)
        (constantPoint 1)) x).symm.trans (h₁ x))
    exact (hx _).symm.trans ((pairValue_map ρ 1 g 1 (1, ()) x).symm.trans (h₃.trans (hx _)))
  exact hg (by simpa [ρ] using Equiv.Perm.inv_eq_iff_eq.1 h₂)

end Finite

end FurtherTheorems.MooreTachikawa.MonoidalTests
