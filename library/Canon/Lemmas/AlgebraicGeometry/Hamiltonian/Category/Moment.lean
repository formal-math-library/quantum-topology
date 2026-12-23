/-
Hamiltonian algebras of two groups as moment algebras.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Category.Fixed
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Evaluation
import Canon.Lemmas.Hopf.ReductiveLinearlyReductive
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Correspondence
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.QuotientProduct
import Canon.FurtherTheorems.MooreTachikawa.Action

/-!
# Hamiltonian algebras as moment algebras

A Hamiltonian algebra of a source `G` and a target `H` is a moment algebra: its symmetries are the
pairs of points and its moments the values of the two comoment maps.  Isomorphisms and composites
of Hamiltonian algebras are those of moment algebras.

## Main definitions

* `HamiltonianAlgebra.Between`: the Hamiltonian algebras of a source and a target.
* `HamiltonianAlgebra.IsMorphism`: those of finite type, reduced if asked for.
* `HamiltonianAlgebra.toMoment`: the moment algebra.

## Main results

* `HamiltonianAlgebra.isomorphic_iff_toMoment`, `HamiltonianAlgebra.isCompositeThrough_iff`: the
  comparison.
-/

noncomputable section

open TensorProduct HopfAlgebra WithConv FurtherTheorems.MooreTachikawa FurtherNotions.Hamiltonian

namespace HamiltonianAlgebra

variable {G H K : ComplexAlgebraicGroup}

/-- A Hamiltonian algebra of a source and a target. -/
abbrev Between (G H : ComplexAlgebraicGroup) : Type 1 :=
  HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ H)

/-- The affine Hamiltonian scheme is of finite type, and reduced if asked for. -/
structure IsMorphism (reduced : Prop) (X : Between G H) : Prop where
  finiteType : Algebra.FiniteType ℂ X.carrier
  isReduced : reduced → IsReduced X.carrier

/-- The action of the source. -/
abbrev source (X : Between G H) : HamiltonianAction X.poisson G :=
  X.action (.inl ())

/-- The action of the target. -/
abbrev target (X : Between G H) : HamiltonianAction X.poisson H :=
  X.action (.inr ())

/-- The two groups commute. -/
theorem commutingActions (X : Between G H) : CommutingActions X.source X.target :=
  ⟨X.act_comm (.inl ()) (.inr ()) (by simp), X.act_comoment (.inl ()) (.inr ()) (by simp),
    X.act_comoment (.inr ()) (.inl ()) (by simp)⟩

/-- The moment algebra of a Hamiltonian algebra, without scaling. -/
abbrev toMoment (X : Between G H) : MomentAlgebra (adProd (adjoint G) (adjoint H)) where
  carrier := X.carrier
  poisson := X.poisson
  act :=
    { toFun := fun s ↦ (X.source.act s.1.ofConv).comp (X.target.act s.2.ofConv)
      map_one' := AlgHom.ext fun x ↦ (X.source.act_unitPoint _).trans (X.target.act_unitPoint x)
      map_mul' := fun s s' ↦ AlgHom.ext fun x ↦ by
        simp only [AlgHom.comp_apply, AlgHom.mul_apply, Prod.fst_mul, Prod.snd_mul]
        rw [← X.commutingActions.act s'.1.ofConv, X.source.act_act, X.target.act_act] }
  act_bracket s a b := by
    simp [HamiltonianAction.act_bracket_apply]
  scale _ := AlgHom.id ℂ _
  act_scale _ _ _ := rfl
  moment := X.source.comoment.coprod X.target.comoment
  act_moment s r := by
    simp [X.commutingActions.act_comoment, X.commutingActions.comoment_act,
      HamiltonianAction.act_comoment_adjoint]

/-- A point of the source acts. -/
theorem toMoment_act_left (X : Between G H) (g : WithConv G.Point) :
    X.toMoment.act (g, 1) = X.source.act g.ofConv :=
  AlgHom.ext fun x ↦ congrArg (X.source.act g.ofConv) (X.target.act_unitPoint x)

/-- A point of the target acts. -/
theorem toMoment_act_right (X : Between G H) (h : WithConv H.Point) :
    X.toMoment.act (1, h) = X.target.act h.ofConv :=
  AlgHom.ext fun _ ↦ X.source.act_unitPoint _

/-- A moment of the source. -/
theorem toMoment_moment_left (X : Between G H) (ξ : G.LieAlg) :
    X.toMoment.moment (ξ, 0) = X.source.comoment ξ :=
  (congrArg (_ + ·) (map_zero X.target.comoment)).trans (add_zero _)

/-- A moment of the target. -/
theorem toMoment_moment_right (X : Between G H) (η : H.LieAlg) :
    X.toMoment.moment (0, η) = X.target.comoment η :=
  (congrArg (· + _) (map_zero X.source.comoment)).trans (zero_add _)

/-- Hamiltonian algebras are isomorphic exactly when their moment algebras are. -/
theorem isomorphic_iff_toMoment {X Y : Between G H} :
    X.Isomorphic Y ↔ X.toMoment.Isomorphic Y.toMoment := by
  rw [isomorphic_iff]
  constructor
  · rintro ⟨e, h₁, h₂, h₃⟩
    exact ⟨e, h₁, fun s a ↦ (h₂ (.inl ()) _ _).trans (congrArg _ (h₂ (.inr ()) _ _)),
      fun _ _ ↦ rfl, fun r ↦ (map_add e _ _).trans
        (congrArg₂ (· + ·) (h₃ (.inl ()) _) (h₃ (.inr ()) _))⟩
  · rintro ⟨e, h₁, h₂, -, h₄⟩
    refine ⟨e, h₁, ?_, ?_⟩
    · rintro (⟨⟩ | ⟨⟩) g a
      · have := h₂ (toConv g, 1) a
        rwa [id_eq, toMoment_act_left, toMoment_act_left] at this
      · have := h₂ (1, toConv g) a
        rwa [id_eq, toMoment_act_right, toMoment_act_right] at this
    · have hl : ∀ ξ, e (X.source.comoment ξ) = Y.source.comoment ξ := fun ξ ↦ by
        have := h₄ (ξ, 0)
        rwa [id_eq, toMoment_moment_left, toMoment_moment_left] at this
      have hr : ∀ η, e (X.target.comoment η) = Y.target.comoment η := fun η ↦ by
        have := h₄ (0, η)
        rwa [id_eq, toMoment_moment_right, toMoment_moment_right] at this
      rintro (⟨⟩ | ⟨⟩) ξ
      exacts [hl ξ, hr ξ]

open Correspondence (middlePoints middleLie)

/-- Over a reductive middle group a composite is a quotient of the product by the diagonal middle
group and the zero fibre of its moment map. -/
theorem isCompositeThrough_iff {reduced : Prop} (hH : IsReductive ℂ H.functions) {X : Between G H}
    {Y : Between H K} {Z : Between G K} : IsCompositeThrough reduced X Y Z ↔
      (X.toMoment.tensor Y.toMoment).IsQuotient (middlePoints G H K)
        (fibreIdeal reduced ((X.toMoment.tensor Y.toMoment).momentIdeal (middleLie G H K)))
        Z.toMoment (fun s ↦ ((s.1, 1), (1, s.2))) (fun r ↦ ((r.1, 0), (0, r.2))) := by
  have : Algebra.Smooth ℂ H.functions := hH.1
  have : Nontrivial H.functions :=
    (Bialgebra.counitAlgHom ℂ H.functions).toRingHom.domain_nontrivial
  obtain ⟨μ, hμ⟩ := RightComodule.exists_isNormalizedIntegral hH.hasStableComplements
  let M := X.toMoment.tensor Y.toMoment
  have hdiag : ∀ g : H.Point, M.act ((1, toConv g), (toConv g, 1)) = diagonalAct X Y () g :=
    fun g ↦ by
      refine (congrArg₂ Algebra.TensorProduct.map (X.toMoment_act_right (toConv g))
        (Y.toMoment_act_left (toConv g)))
  have hS : ∀ x, x ∈ M.fixed (middlePoints G H K) ↔ ∀ k g, diagonalAct X Y k g x = x := fun x ↦ by
    rw [MomentAlgebra.mem_fixed, middlePoints, Set.forall_mem_range]
    exact ⟨fun h _ g ↦ (DFunLike.congr_fun (hdiag g) x).symm.trans (h (toConv g)),
      fun h g ↦ (DFunLike.congr_fun (hdiag g.ofConv) x).trans (h () g.ofConv)⟩
  have hI : M.momentIdeal (middleLie G H K) = momentIdeal X Y := by
    have h : ∀ η : H.LieAlg, M.moment ((0, η), (η, 0)) =
        X.target.comoment η ⊗ₜ 1 + 1 ⊗ₜ Y.source.comoment η := fun η ↦
      congrArg₂ (fun x y ↦ x ⊗ₜ[ℂ] (1 : Y.carrier) + (1 : X.carrier) ⊗ₜ[ℂ] y)
        (X.toMoment_moment_right η) (Y.toMoment_moment_left η)
    rw [MomentAlgebra.momentIdeal, middleLie, ← Set.range_comp, momentIdeal]
    exact congrArg Ideal.span (Set.ext fun z ↦ ⟨fun ⟨η, hη⟩ ↦ ⟨⟨(), η⟩, (h η).symm.trans hη⟩,
      fun ⟨p, hp⟩ ↦ ⟨p.2, (h p.2).trans hp⟩⟩)
  have hact : ∀ (s : WithConv G.Point × WithConv K.Point) (x : X.carrier ⊗[ℂ] Y.carrier),
      M.act ((s.1, 1), (1, s.2)) x = ((outer X Y).action (.inl ())).act s.1.ofConv
        (((outer X Y).action (.inr ())).act s.2.ofConv x) := fun s x ↦ by
    rw [outer_act_inl, outer_act_inr, MomentAlgebra.tensor_act, toMoment_act_right,
      toMoment_act_left, ← AlgHom.comp_apply (Algebra.TensorProduct.map _ _),
      ← Algebra.TensorProduct.map_comp]
    rfl
  have hmom : ∀ r : G.LieAlg × K.LieAlg, M.moment ((r.1, 0), (0, r.2)) =
      ((outer X Y).action (.inl ())).comoment r.1 + ((outer X Y).action (.inr ())).comoment r.2 :=
    fun r ↦ congrArg₂ (fun x y ↦ x ⊗ₜ[ℂ] (1 : Y.carrier) + (1 : X.carrier) ⊗ₜ[ℂ] y)
      (X.toMoment_moment_left r.1) (Y.toMoment_moment_right r.2)
  rw [isCompositeThrough_iff_fixed (μ := fun _ ↦ μ) (fun _ ↦ hμ) hS, hI]
  refine exists_congr fun π ↦ ⟨fun h ↦ ⟨h.surjective, h.eq_zero_iff,
    fun x y ↦ h.bracket x y x.2 y.2, fun s x ↦ ?_, fun c x ↦ ⟨x, ?_, rfl⟩, fun r ↦ ?_⟩,
    fun h ↦ ⟨fun x ↦ (h.surjective x).imp fun z hz ↦ ⟨z.2, hz⟩, h.eq_zero_iff,
      fun x y _ _ ↦ h.bracket x y, ?_, ?_⟩⟩
  · obtain ⟨r, hr, hr'⟩ := h.act (.inr ()) s.2.ofConv x
    obtain ⟨q, hq, hq'⟩ := h.act (.inl ()) s.1.ofConv r
    exact ⟨q, hq.trans ((congrArg _ hr).trans (hact s x).symm), hq'.trans (congrArg _ hr')⟩
  · exact (DFunLike.congr_fun Algebra.TensorProduct.map_id _).symm
  · obtain ⟨x, hx, hx'⟩ := h.comoment (.inl ()) r.1
    obtain ⟨y, hy, hy'⟩ := h.comoment (.inr ()) r.2
    exact ⟨x + y, (congrArg₂ (· + ·) hx hy).trans (hmom r).symm,
      (map_add π x y).trans (congrArg₂ (· + ·) hx' hy')⟩
  · rintro (⟨⟩ | ⟨⟩) g x
    · obtain ⟨r, hr, hr'⟩ := h.act (toConv g, 1) x
      rw [toMoment_act_left] at hr'
      exact ⟨r, (hr.trans (hact (toConv g, 1) x)).trans
        (congrArg _ ((outer X Y).target.act_unitPoint _)), hr'⟩
    · obtain ⟨r, hr, hr'⟩ := h.act (1, toConv g) x
      rw [toMoment_act_right] at hr'
      exact ⟨r, (hr.trans (hact (1, toConv g) x)).trans
        ((outer X Y).source.act_unitPoint _), hr'⟩
  · have hl : ∀ ξ, ∃ r : M.fixed (middlePoints G H K), r.1 = (outer X Y).source.comoment ξ ∧
        π r = Z.source.comoment ξ := fun ξ ↦ by
      obtain ⟨r, hr, hr'⟩ := h.moment (ξ, 0)
      rw [toMoment_moment_left] at hr'
      exact ⟨r, (hr.trans (hmom (ξ, 0))).trans
        ((congrArg (_ + ·) (map_zero (outer X Y).target.comoment)).trans (add_zero _)), hr'⟩
    have hr : ∀ ζ, ∃ r : M.fixed (middlePoints G H K), r.1 = (outer X Y).target.comoment ζ ∧
        π r = Z.target.comoment ζ := fun ζ ↦ by
      obtain ⟨r, hr, hr'⟩ := h.moment (0, ζ)
      rw [toMoment_moment_right] at hr'
      exact ⟨r, (hr.trans (hmom (0, ζ))).trans
        ((congrArg (· + _) (map_zero (outer X Y).source.comoment)).trans (zero_add _)), hr'⟩
    rintro (⟨⟩ | ⟨⟩) ξ
    exacts [hl ξ, hr ξ]

end HamiltonianAlgebra
