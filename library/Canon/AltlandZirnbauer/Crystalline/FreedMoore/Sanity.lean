import Canon.AltlandZirnbauer.BandInsulator.Sanity
import Canon.Lemmas.BandInsulator.FreedMooreComparison
import Canon.Lemmas.FurtherTheory.BandInsulator.KitaevTrivial
import Canon.Lemmas.FurtherTheory.BandInsulator.OddEquivalence
import Canon.Lemmas.KTheory.ChernLine

/-!
# Freed and Moore's groups: examples and properties

Odd automorphisms, the universal property and the values of the K-group at a point, with and without
odd elements, and the reduced phases of insulators of the classes A, D and AIII.
-/

noncomputable section

open Bundle KTheory KTheory.TwistedSanity Supplements Supplements.BandSanity
open AltlandZirnbauer.BandSanity

namespace AltlandZirnbauer.FreedMooreSanity

variable {τ : EquivariantTwist} {P Q R : GradedTwistedBundle τ (.trivial τ)}

/-! ### Odd automorphisms -/

/-- **The signs of the odd elements**: instead of an odd automorphism that commutes with the action
one may ask for one that meets each element of the group with its sign. -/
theorem hasOddLinear_iff_meets_signs : P.HasOddLinearAutomorphism ↔
    ∃ u : ∀ x, P.bundle.E x ≃ₗ[ℂ] P.bundle.E x,
      IsContinuous P.toTwistedBundle (fun x => u x) ∧
      IsContinuous P.toTwistedBundle (fun x => (u x).symm) ∧ IsOddMap P (fun x => u x) ∧
      MeetsAction P.toTwistedBundle τ.paritySign fun x => u x := by
  let γ (x : τ.space) : P.bundle.E x ≃ₗ[ℂ] P.bundle.E x :=
    .ofInvolutive (P.grading.toFun x) (P.grading.toFun_toFun x)
  have hγ : ∀ (e : τ.extension.carrier) {x y : τ.space}
      (h : y = τ.act (τ.extension.ext.rightHom e) x) (v : P.bundle.E x),
      P.op e h (γ x v) = ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) •
        γ y (P.op e h v) := P.grading.op_toFun
  have hs : ∀ s : ℤˣ, ((s : ℤ) : ℂ) * ((s : ℤ) : ℂ) = 1 := fun s => by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  constructor
  · rintro ⟨u, hc, hc', hg, ha⟩
    exact ⟨fun x => (γ x).trans (u x), hc.comp P.grading.continuous_toFun,
      P.grading.continuous_toFun.comp hc', fun x v => hg x (γ x v), fun e {x y} h v =>
        (ha e h (γ x v)).trans ((congrArg (u y) (hγ e h v)).trans (map_smul (u y) _ _))⟩
  · rintro ⟨u, hc, hc', hg, ha⟩
    refine ⟨fun x => (γ x).trans (u x), hc.comp P.grading.continuous_toFun,
      P.grading.continuous_toFun.comp hc', fun x v => hg x (γ x v), fun e {x y} h v =>
        (ha e h (γ x v)).trans ?_⟩
    have h₁ := congrArg (fun w => ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) • u y w)
      (hγ e h v)
    refine h₁.trans ?_
    show _ • u y _ = u y (γ y _)
    rw [map_smul, smul_smul, hs, one_smul]

/-- **The even and the odd part have one character** on a bundle with an odd automorphism: an
element that fixes a point and acts linearly there has supertrace zero. -/
theorem hasOddLinear_supertrace (hP : P.HasOddLinearAutomorphism) (e : τ.extension.carrier)
    {x : τ.space} (h : x = τ.act (τ.extension.ext.rightHom e) x) (a : FibreEnd P.toTwistedBundle x)
    (ha : ∀ v, a v = P.op e h (P.grading.toFun x v)) : LinearMap.trace ℂ _ a = 0 := by
  obtain ⟨u, -, -, hg, ho⟩ := hP
  refine Supplements.TwistedSanity.trace_eq_zero_of_anticommute a (u x) fun v => ?_
  rw [ha, ha, ← ho, hg, map_neg]

/-! ### The K-group -/

/-- **The universal property**: an additive function on graded bundles that vanishes on those with
an odd automorphism factors through the group in one way. -/
theorem existsUnique_hom {G : Type*} [AddCommGroup G] (f : GradedTwistedBundle τ (.trivial τ) → G)
    (hs : ∀ P Q R : GradedTwistedBundle τ (.trivial τ), P.IsDirectSum Q R → f P = f Q + f R)
    (ho : ∀ P : GradedTwistedBundle τ (.trivial τ), P.HasOddLinearAutomorphism → f P = 0) :
    ∃! F : FreedMooreK τ →+ G, ∀ P, F (.mk P) = f P :=
  ⟨FreedMooreK.liftHom f hs ho, FreedMooreK.liftHom_mk f hs ho, fun _ hF =>
    FreedMooreK.hom_ext fun P => (hF P).trans (FreedMooreK.liftHom_mk f hs ho P).symm⟩

/-- **The relations**: a direct sum has the sum of the classes, and a bundle with an odd
automorphism has class zero. -/
theorem mk_relations : (P.IsDirectSum Q R → FreedMooreK.mk P = .mk Q + .mk R) ∧
    (P.HasOddLinearAutomorphism → FreedMooreK.mk P = 0) :=
  ⟨FreedMooreK.mk_of_isDirectSum, FreedMooreK.mk_of_hasOddLinearAutomorphism⟩

/-- **The class of a graded bundle** exhausts the group, and two bundles have one class exactly if
they become isomorphic after bundles with odd automorphisms are added to them. -/
theorem class_iff : (∀ a : FreedMooreK τ, ∃ P, .mk P = a) ∧
    ∀ P Q : GradedTwistedBundle τ (.trivial τ), FreedMooreK.mk P = .mk Q ↔
      ∃ A B : GradedTwistedBundle τ (.trivial τ), A.HasOddLinearAutomorphism ∧
        B.HasOddLinearAutomorphism ∧ (sumGraded P A).Iso (sumGraded Q B) :=
  ⟨exists_mk_eq, fun _ _ => FreedMooreK.mk_eq_iff_iso_add_odd⟩

/-- **The class determines the supercharacter of the group**: the trace of an element that fixes a
point and acts linearly there, after the gradation, is an additive function of the class. -/
theorem exists_linear_supertrace (e : τ.extension.carrier) {x : τ.space}
    (h : x = τ.act (τ.extension.ext.rightHom e) x)
    (hφ : τ.antilinearSign (τ.extension.ext.rightHom e) = 1) :
    ∃ χ : FreedMooreK τ →+ ℂ, ∀ (P : GradedTwistedBundle τ (.trivial τ))
      (a : FibreEnd P.toTwistedBundle x), (∀ v, a v = P.op e h (P.grading.toFun x v)) →
        χ (.mk P) = LinearMap.trace ℂ _ a := by
  choose f hf using fun P : GradedTwistedBundle τ (.trivial τ) =>
    exists_opEquiv P.toTwistedBundle e h hφ
  refine ⟨FreedMooreK.liftHom
    (fun P => LinearMap.trace ℂ _ ((f P).toLinearMap ∘ₗ P.grading.toFun x)) ?_ fun P hP =>
      hasOddLinear_supertrace hP e h _ fun v => hf P _, fun P a ha =>
    (FreedMooreK.liftHom_mk _ _ _ P).trans
      (congrArg _ (LinearMap.ext fun v => (hf P _).trans (ha v).symm))⟩
  rintro P Q R ⟨s, ⟨-, -, hs⟩, hg, -⟩
  have := fibre_finite Q.toTwistedBundle x
  have := fibre_finite R.toTwistedBundle x
  refine trace_sum (s x) _ _ _ fun v => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hf, hs e h, hg]

/-- **Equal characters**: an even and an odd line on which the group acts by one character have an
odd automorphism, their exchange, and class zero. -/
theorem balanced_mk : balanced.HasOddLinearAutomorphism ∧ FreedMooreK.mk balanced = 0 := by
  have h : balanced.HasOddLinearAutomorphism :=
    ⟨fun _ => swap, continuous_pointMap swap.toLinearMap, continuous_pointMap swap.symm.toLinearMap,
      fun _ => swap_diagSign, fun e _ _ _ (v : Fin 2 → ℂ) => by
        show pointOp LinearMap.id e (swap v) = swap (pointOp LinearMap.id e v)
        simp [pointOp]⟩
  exact ⟨h, FreedMooreK.mk_of_hasOddLinearAutomorphism h⟩

/-- **Different characters**: an even and an odd line on which the group acts by different
characters have a class other than zero. -/
theorem unbalanced_mk_ne_zero : FreedMooreK.mk unbalanced ≠ 0 := fun h => by
  obtain ⟨χ, hχ⟩ := exists_linear_supertrace (τ := pointTwist) (SemidirectProduct.inr (-1 : ℤˣ))
    (x := PUnit.unit) rfl rfl
  have h₁ := hχ unbalanced (LinearMap.id : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) fun v : Fin 2 → ℂ => by
    show v = pointOp diagSign (SemidirectProduct.inr (-1 : ℤˣ)) (diagSign v)
    simp [pointOp, diagSign_sq]
  have h₂ : LinearMap.trace ℂ (Fin 2 → ℂ) LinearMap.id = 0 := by
    rw [← map_zero χ, ← h]
    exact h₁.symm
  rw [LinearMap.trace_id, Module.finrank_fin_fun] at h₂
  exact absurd h₂ (by norm_num)

/-- **The action matters**: some bundle has an automorphism that exchanges even and odd vectors and
a class other than zero, since no such automorphism commutes with the action. -/
theorem exists_exchange_mk_ne_zero :
    ∃ (τ : EquivariantTwist) (P : GradedTwistedBundle τ (.trivial τ)),
      (∃ u : ∀ x, P.bundle.E x ≃ₗ[ℂ] P.bundle.E x,
        Continuous (fun p : TotalSpace ℂ P.bundle.E =>
          (⟨p.proj, u p.proj p.snd⟩ : TotalSpace ℂ P.bundle.E)) ∧
        Continuous (fun p : TotalSpace ℂ P.bundle.E =>
          (⟨p.proj, (u p.proj).symm p.snd⟩ : TotalSpace ℂ P.bundle.E)) ∧
        ∀ x v, u x (P.grading.toFun x v) = -P.grading.toFun x (u x v)) ∧ FreedMooreK.mk P ≠ 0 :=
  ⟨_, unbalanced, ⟨fun _ => swap, continuous_pointMap swap.toLinearMap,
    continuous_pointMap swap.symm.toLinearMap, fun _ => swap_diagSign⟩, unbalanced_mk_ne_zero⟩

/-- **A bundle that is zero over every point and not zero over the torus**: an even line bundle
without a section and an odd trivial line bundle have no odd automorphism. -/
theorem chernLine_not_hasOddLinear : ¬ ChernLine.graded.HasOddLinearAutomorphism := by
  intro ⟨u, hc, hc', hg, ho⟩
  obtain ⟨r, hr⟩ := AdditionalLemmas.exists_gradation_of_odd rfl u hc hc' hg ho
  exact ChernLine.not_hasOddInvolution (hasOddInvolution_of_gradation r hr)

/-- **Odd automorphisms of the fibres do not make one of the bundle**: the bundle of
`chernLine_not_hasOddLinear` has one on every fibre, and they commute with the action. -/
theorem exists_odd_fibres_not_hasOddLinear :
    ∃ (τ : EquivariantTwist) (P : GradedTwistedBundle τ (.trivial τ))
      (q : ∀ x, FibreEnd P.toTwistedBundle x),
      (∀ x v, q x (q x v) = v) ∧ IsOddMap P (fun x => q x) ∧
      MeetsAction P.toTwistedBundle 1 (fun x => q x) ∧ ¬ P.HasOddLinearAutomorphism := by
  obtain ⟨q, hq, hg, ho⟩ := ChernLine.exists_odd
  exact ⟨_, ChernLine.graded, q, hq, hg, fun e {x y} h v => (ho e h v).trans (by simp; rfl),
    chernLine_not_hasOddLinear⟩

/-- The value at the point with the trivial group is `ℤ`, by the dimension of the even part less
that of the odd part. -/
theorem exists_addEquiv_int : ∃ e : FreedMooreK trivialTwist ≃+ ℤ,
    ∀ P : GradedTwistedBundle trivialTwist (.trivial _),
      LinearMap.trace ℂ (P.bundle.E PUnit.unit) (P.grading.toFun PUnit.unit) = (e (.mk P) : ℂ) := by
  have : CompactSpace trivialTwist.space := inferInstanceAs (CompactSpace PUnit.{1})
  have : T2Space trivialTwist.space := inferInstanceAs (T2Space PUnit.{1})
  have : Finite trivialTwist.sym := inferInstanceAs (Finite PUnit.{1})
  have : Fintype (trivialTwist.sym ⧸ trivialTwist.kernel) := Fintype.ofFinite _
  obtain ⟨κ, hκ, -⟩ := FreedMooreK.existsUnique_karoubiK_addEquiv (τ := trivialTwist) rfl
  obtain ⟨e, he⟩ := karoubiK_point
  refine ⟨κ.trans e, fun P => mul_left_cancel₀ (two_ne_zero' ℂ) ?_⟩
  rw [AddEquiv.trans_apply, hκ]
  exact (traceAt_ofGraded P _).symm.trans ((KaroubiK.traceAt_mk _ _).trans (he _))

/-- Two points exchanged by an element that acts linearly and is odd. -/
abbrev exchangeTwist : EquivariantTwist :=
  splitTwist ℤˣ (1 : ℤˣ →* ℤˣ) (MonoidHom.id ℤˣ) (fun g => ⟨fun x => g * x, by fun_prop⟩) one_mul
    mul_assoc

/-- The trivial line, on which the extended group acts by its phases, even over one of the two
points and odd over the other. -/
def exchangeLine : GradedTwistedBundle exchangeTwist (.trivial _) :=
  .ofGradation (E := operatorBundle (n := 1) (fun e _ => pointOp LinearMap.id e)
      (fun e _ => map_add (pointOp LinearMap.id e)) (fun e _ => map_smul (pointOp LinearMap.id e))
      (fun e e' _ => pointOp_mul LinearMap.id (fun _ => rfl) e e')
      (fun z _ => pointOp_inl LinearMap.id z) (fun _ _ => pointOp_inl LinearMap.id 1)
      fun e => (LinearMap.continuous_of_finiteDimensional
        (pointOp LinearMap.id e : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ))).comp continuous_snd)
    { toFun := fun x : ℤˣ => (((x : ℤ) : ℂ) • LinearMap.id : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ))
      toFun_toFun := fun x (v : Fin 1 → ℂ) => by
        show ((x : ℤ) : ℂ) • ((x : ℤ) : ℂ) • v = v
        rcases Int.units_eq_one_or x with rfl | rfl <;> simp
      continuous_toFun :=
        have hi := product_isInducing ℤˣ 1
        hi.continuous_iff.2 ((continuous_fst.comp hi.continuous).prodMk
          (((continuous_of_discreteTopology (f := fun n : ℤ => (n : ℂ))).comp
            (Units.continuous_val.comp (continuous_fst.comp hi.continuous))).smul
              (continuous_snd.comp hi.continuous)))
      op_toFun := fun e {x y} h (v : Fin 1 → ℂ) => by
        obtain rfl : y = (e : Circle ⋊[signAut (1 : ℤˣ →* ℤˣ)] ℤˣ).right * x := h
        refine (map_smul (pointOp LinearMap.id e) ((x : ℤ) : ℂ) v).trans ?_
        show _ = (((e : Circle ⋊[signAut (1 : ℤˣ →* ℤˣ)] ℤˣ).right : ℤ) : ℂ) •
          ((((e : Circle ⋊[signAut (1 : ℤˣ →* ℤˣ)] ℤˣ).right * x : ℤˣ) : ℤ) : ℂ) •
            pointOp LinearMap.id e v
        rcases Int.units_eq_one_or (e : Circle ⋊[signAut (1 : ℤˣ →* ℤˣ)] ℤˣ).right with hg | hg <;>
          simp [hg] }

/-- **With odd elements the group need not be zero**: the class of the line over two exchanged
points has infinite order. -/
theorem exchangeLine_nsmul_ne_zero (n : ℕ) (hn : n ≠ 0) :
    n • FreedMooreK.mk exchangeLine ≠ 0 := fun h => by
  obtain ⟨χ, hχ⟩ := exists_linear_supertrace (τ := exchangeTwist) 1 (x := (1 : ℤˣ)) rfl rfl
  have h₁ := hχ exchangeLine (LinearMap.id : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) fun v : Fin 1 → ℂ => by
    show v = pointOp LinearMap.id 1 ((((1 : ℤˣ) : ℤ) : ℂ) • v)
    simp [pointOp]
  have h₂ := congrArg χ h
  rw [map_nsmul, h₁, map_zero] at h₂
  change n • LinearMap.trace ℂ (Fin 1 → ℂ) LinearMap.id = 0 at h₂
  rw [LinearMap.trace_id, Module.finrank_fin_fun] at h₂
  exact hn (by simpa using h₂)

/-! ### Values at a point with odd elements -/

/-- Over a point linear maps of the fibre are continuous on the total space. -/
theorem isContinuous_of_subsingleton [Subsingleton τ.space] (E : TwistedBundle τ)
    (u : ∀ x, FibreEnd E x) : IsContinuous E fun x => u x := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨F, i₁, i₂, i₃, U, φ, ψ, -, hx, h₁, -, c, c'⟩ := E.bundle.locallyTrivial p.proj
  have hU : U = Set.univ := Set.eq_univ_of_forall fun y => Subsingleton.elim p.proj y ▸ hx
  subst hU
  rw [Set.preimage_univ, continuousOn_univ] at c
  rw [Set.univ_prod_univ, continuousOn_univ] at c'
  let A : F →ₗ[ℂ] F := φ p.proj ∘ₗ u p.proj ∘ₗ ψ p.proj
  refine ((c'.comp (c.fst.prodMk ((LinearMap.continuous_of_finiteDimensional A).comp c.snd))).congr
    fun q => ?_).continuousAt
  obtain ⟨y, v⟩ := q
  obtain rfl : y = p.proj := Subsingleton.elim _ _
  simp [A, h₁]

/-- A linear involution and an antilinear map that anticommutes with it and has a real square: some
linear automorphism anticommutes with the first and commutes with the second. -/
theorem exists_odd_commuting {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (γ : V →ₗ[ℂ] V) (hγ : ∀ v, γ (γ v) = v) (C : V →ₛₗ[starRingEnd ℂ] V)
    (hC : ∀ v, C (γ v) = -γ (C v)) {z : ℂ} (hz : starRingEnd ℂ z = z) (hz' : z ≠ 0)
    (hCC : ∀ v, C (C v) = z • v) :
    ∃ u : V ≃ₗ[ℂ] V, (∀ v, u (γ v) = -γ (u v)) ∧ ∀ v, C (u v) = u (C v) := by
  obtain ⟨n, s, f, hf⟩ := exists_diagonal γ hγ
  let K : V →ₛₗ[starRingEnd ℂ] V :=
    { toFun := fun v => f.symm fun i => starRingEnd ℂ (f v i)
      map_add' := fun v w => by
        rw [← map_add]
        exact congrArg f.symm (funext fun i => by simp)
      map_smul' := fun a v => by
        rw [← map_smul]
        exact congrArg f.symm (funext fun i => by simp) }
  have hK : ∀ v, K (K v) = v := fun v => f.injective (funext fun i => by simp [K])
  have hKγ : ∀ v, K (γ v) = γ (K v) := fun v => f.injective (funext fun i => by
    simp [K, hf, signDiag_apply])
  let D : V →ₗ[ℂ] V :=
    { toFun := fun v => C (K v)
      map_add' := fun v w => by simp
      map_smul' := fun a v => by simp [LinearMap.map_smulₛₗ] }
  let D' : V →ₗ[ℂ] V :=
    { toFun := fun v => K (C v)
      map_add' := fun v w => by simp
      map_smul' := fun a v => by simp [LinearMap.map_smulₛₗ] }
  have h₁ : ∀ v, D (γ v) = -γ (D v) := fun v => (congrArg C (hKγ v)).trans (hC (K v))
  have h₂ : ∀ v, D' (γ v) = -γ (D' v) := fun v =>
    (congrArg K (hC v)).trans ((map_neg K _).trans (congrArg Neg.neg (hKγ (C v))))
  have h₃ : ∀ v, D (D' v) = z • v := fun v => (congrArg C (hK (C v))).trans (hCC v)
  have h₄ : ∀ v, D' (D v) = z • v := fun v =>
    (congrArg K (hCC (K v))).trans ((LinearMap.map_smulₛₗ K z _).trans (by rw [hz, hK]))
  have h₅ : ∀ v, C (D v) = D' (C v) := fun v =>
    (hCC (K v)).trans (((LinearMap.map_smulₛₗ K z v).trans (by rw [hz])).symm.trans
      (congrArg K (hCC v).symm))
  have h₆ : ∀ v, C (D' v) = D (C v) := fun _ => rfl
  let u : V →ₗ[ℂ] V := (2⁻¹ : ℂ) • (D - γ ∘ₗ D + D' + γ ∘ₗ D')
  have hu : ∀ v, u v = (2⁻¹ : ℂ) • (D v - γ (D v) + D' v + γ (D' v)) := fun _ => rfl
  have huu : ∀ v, u (u v) = z • v := fun v => by
    simp only [hu, map_add, map_sub, map_neg, map_smul, h₁, h₂, h₃, h₄, hγ]
    module
  refine ⟨.ofLinearMap u (z⁻¹ • u) ?_ ?_, fun v => ?_, fun v => ?_⟩
  · ext v
    simp [huu, smul_smul, hz']
  · ext v
    simp [huu, smul_smul, hz']
  · show u (γ v) = -γ (u v)
    simp only [hu, map_add, map_sub, map_neg, map_smul, h₁, h₂, hγ]
    module
  · show C (u v) = u (C v)
    simp only [hu, map_add, map_sub, LinearMap.map_smulₛₗ, map_inv₀, map_ofNat, hC, h₅, h₆]
    module

/-- **Particle-hole symmetries at a point**: if the group consists of phases and one odd antilinear
element up to phases, then every graded bundle has an odd automorphism, whether the square of the
element is `1` as in the class D or `-1` as in the class C. -/
theorem hasOddLinear_of_antilinear [Subsingleton τ.space] (e : τ.extension.carrier)
    (hφ : τ.antilinearSign (τ.extension.ext.rightHom e) = -1)
    (hc : τ.paritySign (τ.extension.ext.rightHom e) = -1)
    (he : ∀ g : τ.extension.carrier, ∃ z, g = τ.extension.ext.inl z ∨ g = τ.extension.ext.inl z * e)
    (P : GradedTwistedBundle τ (.trivial τ)) : P.HasOddLinearAutomorphism := by
  have : ∀ x, ∃ u : P.bundle.E x ≃ₗ[ℂ] P.bundle.E x,
      (∀ v, u (P.grading.toFun x v) = -P.grading.toFun x (u v)) ∧
      ∀ (h : x = τ.act (τ.extension.ext.rightHom e) x) v, P.op e h (u v) = u (P.op e h v) :=
    fun x => by
      have h : x = τ.act (τ.extension.ext.rightHom e) x := Subsingleton.elim _ _
      let C : P.bundle.E x →ₛₗ[starRingEnd ℂ] P.bundle.E x :=
        { toFun := P.op e h
          map_add' := map_add (P.op e h)
          map_smul' := fun a v => ((P.op e h).map_smulₛₗ a v).trans (by simp [signConj, hφ]) }
      obtain ⟨z, hz⟩ : ∃ z, e * e = τ.extension.ext.inl z := by
        obtain ⟨z, hz | hz⟩ := he (e * e)
        · exact ⟨z, hz⟩
        · have h₁ := congrArg (fun g => τ.antilinearSign (τ.extension.ext.rightHom g)) hz
          simp [hφ] at h₁
      have hz' : z⁻¹ = z := by
        have h₁ := τ.extension.conj_inl e z
        rw [← hz, ← mul_assoc, mul_inv_cancel_right, hφ, hz] at h₁
        exact ((τ.extension.ext.inl_injective h₁).trans (zpow_neg_one z)).symm
      have := fibre_finite P.toTwistedBundle x
      obtain ⟨u, hu, hu'⟩ := exists_odd_commuting (P.grading.toFun x) (P.grading.toFun_toFun x) C
        (fun v => (P.grading.op_toFun e h v).trans (by simp [hc, C])) (z := z)
        ((Circle.coe_inv_eq_conj z).symm.trans (by rw [hz'])) z.coe_ne_zero fun v => by
          have key : ∀ g, g = τ.extension.ext.inl z →
              ∀ (hg : x = τ.act (τ.extension.ext.rightHom g) x) v, P.op g hg v = (z : ℂ) • v := by
            rintro _ rfl hg v
            exact P.op_inl z hg v
          have h' : x = τ.act (τ.extension.ext.rightHom (e * e)) x := Subsingleton.elim _ _
          exact (P.op_mul e e h h h' v).symm.trans (key _ hz h' v)
      exact ⟨u, hu, fun _ => hu'⟩
  choose u hu hu' using this
  refine ⟨u, isContinuous_of_subsingleton _ fun x => (u x).toLinearMap,
    isContinuous_of_subsingleton _ fun x => (u x).symm.toLinearMap, hu, fun g {x y} h v => ?_⟩
  obtain rfl : x = y := Subsingleton.elim _ _
  obtain ⟨z, rfl | rfl⟩ := he g
  · rw [P.op_inl, P.op_inl, map_smul]
  · have hx : x = τ.act (τ.extension.ext.rightHom e) x := Subsingleton.elim _ _
    have hz : x = τ.act (τ.extension.ext.rightHom (τ.extension.ext.inl z)) x :=
      Subsingleton.elim _ _
    rw [P.op_mul _ e hx hz h, P.op_mul _ e hx hz h, P.op_inl, P.op_inl, hu', map_smul]

/-- **An odd symmetry that commutes with all the others** and acts linearly and trivially on the
space, as a chiral symmetry does, is an odd automorphism of every graded bundle. -/
theorem hasOddLinear_of_central (e : τ.extension.carrier)
    (hφ : τ.antilinearSign (τ.extension.ext.rightHom e) = 1)
    (hc : τ.paritySign (τ.extension.ext.rightHom e) = -1)
    (hx : ∀ x, x = τ.act (τ.extension.ext.rightHom e) x) (he : ∀ g, e * g = g * e)
    (P : GradedTwistedBundle τ (.trivial τ)) : P.HasOddLinearAutomorphism := by
  choose u hu using fun x => exists_opEquiv P.toTwistedBundle e (hx x) hφ
  have hx' : ∀ x, x = τ.act (τ.extension.ext.rightHom e⁻¹) x := fun x => by
    rw [map_inv]; exact ((congrArg _ (hx x)).trans (inv_act_act _ x)).symm
  have hu' : ∀ x v, (u x).symm v = P.op e⁻¹ (hx' x) v := fun x v => by
    obtain ⟨w, rfl⟩ := (u x).surjective v
    rw [(u x).symm_apply_apply, hu, op_inv_op]
  refine ⟨u, (P.continuous_op e).congr fun p => (op_total P.toTwistedBundle e rfl (hx _) _).trans
      (by rw [hu]), (P.continuous_op e⁻¹).congr fun p =>
        (op_total P.toTwistedBundle e⁻¹ rfl (hx' _) _).trans (by rw [hu']),
    fun x v => ?_, fun g {x y} h v => ?_⟩
  · rw [hu, hu, P.grading.op_toFun, hc]
    simp
  · have key : ∀ a, a = e * g → ∀ (k : y = τ.act (τ.extension.ext.rightHom a) x),
        P.op a k v = P.op e (hx y) (P.op g h v) := by
      rintro _ rfl k
      exact P.op_mul e g h (hx y) k v
    have k : y = τ.act (τ.extension.ext.rightHom (g * e)) x := by
      rw [map_mul, τ.act_mul, ← hx, h]
    rw [hu, hu]
    exact (P.op_mul g e (hx x) h k v).symm.trans (key _ (he g).symm k)

/-- If all graded bundles have odd automorphisms, the group is zero. -/
theorem subsingleton_of_hasOddLinear
    (h : ∀ P : GradedTwistedBundle τ (.trivial τ), P.HasOddLinearAutomorphism) :
    Subsingleton (FreedMooreK τ) :=
  subsingleton_iff_forall_eq 0 |>.2 fun a => by
    obtain ⟨P, rfl⟩ := exists_mk_eq a
    exact FreedMooreK.mk_of_hasOddLinearAutomorphism (h P)

/-- A particle-hole symmetry of square `-1` at a point, as in the class C. -/
abbrev quaternionicTwist : EquivariantTwist := kramersPairing.twist (MonoidHom.id ℤˣ)

/-- The lift of the particle-hole symmetry that acts by the quaternion `j`. -/
def quaternionicLift : quaternionicTwist.extension.carrier := (⟨1, -1⟩ : kramersPairing.Carrier)

/-- The extended group consists of the phases and their products with the lift. -/
theorem eq_inl_or_eq_inl_mul (g : quaternionicTwist.extension.carrier) :
    ∃ z, g = quaternionicTwist.extension.ext.inl z ∨
      g = quaternionicTwist.extension.ext.inl z * quaternionicLift := by
  obtain ⟨z, s⟩ := (g : kramersPairing.Carrier)
  refine ⟨z, ?_⟩
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact Or.inl rfl
  · refine Or.inr ?_
    show (⟨z, -1⟩ : kramersPairing.Carrier) = ⟨z * signAct 1 1 * 1, 1 * -1⟩
    simp [signAct]

/-- `ℂ²` with an even and an odd line, which the quaternion `j` exchanges. -/
def quaternionicPlane : GradedTwistedBundle quaternionicTwist (.trivial _) :=
  .ofGradation (E := operatorBundle (n := 2) (fun e _ => kramersOp e) (fun e _ => kramersOp_add e)
      (fun e _ => kramersOp_smul e) (fun e e' _ => kramersOp_mul e e') (fun z _ => kramersOp_inl z)
      (fun _ _ => kramersOp_inl 1) fun e => (continuous_kramersOp e).comp continuous_snd)
    { toFun := fun _ => diagSign
      toFun_toFun := fun _ => diagSign_sq
      continuous_toFun := continuous_pointMap diagSign
      op_toFun := fun e {x y} _ (v : Fin 2 → ℂ) => by
        show kramersOp e (diagSign v) =
          (((e : kramersPairing.Carrier).base : ℤ) : ℂ) • diagSign (kramersOp e v)
        rcases Int.units_eq_one_or (e : kramersPairing.Carrier).base with hg | hg <;>
          ext i <;> fin_cases i <;> simp [kramersOp, hg, diagSign_apply, quaternionJ] }

/-- **Values at a point with one odd element**: the group is zero if the element is linear, as in
the class AIII, and if it is antilinear with square `1` or `-1`, as in the classes D and C. -/
theorem subsingleton_point : Subsingleton (FreedMooreK oddPointTwist) ∧
    Subsingleton (FreedMooreK particleHoleTwist) ∧
      Subsingleton (FreedMooreK quaternionicTwist) := by
  refine ⟨subsingleton_of_hasOddLinear <| hasOddLinear_of_central (τ := oddPointTwist)
      (SemidirectProduct.inr (-1 : ℤˣ) : Circle ⋊[signAut (1 : ℤˣ →* ℤˣ)] ℤˣ) rfl rfl
      (fun _ => rfl) fun g => ?_,
    subsingleton_of_hasOddLinear <| hasOddLinear_of_antilinear (τ := particleHoleTwist)
      (SemidirectProduct.inr (-1 : ℤˣ) : RealExt) rfl rfl fun g => ?_,
    subsingleton_of_hasOddLinear <| hasOddLinear_of_antilinear quaternionicLift rfl rfl
      eq_inl_or_eq_inl_mul⟩
  · refine SemidirectProduct.ext ?_ (mul_comm _ (g : Circle ⋊[signAut (1 : ℤˣ →* ℤˣ)] ℤˣ).right)
    show (1 : Circle) * signAut 1 (-1) (g : Circle ⋊[signAut (1 : ℤˣ →* ℤˣ)] ℤˣ).left =
      (g : Circle ⋊[signAut (1 : ℤˣ →* ℤˣ)] ℤˣ).left * signAut 1 _ 1
    rw [signAut_one_apply, map_one, one_mul, mul_one]
  · have h := SemidirectProduct.inl_left_mul_inr_right (g : RealExt)
    refine ⟨(g : RealExt).left, (Int.units_eq_one_or (g : RealExt).right).imp (fun hg => ?_)
      fun hg => ?_⟩
    · rw [hg, map_one, mul_one] at h
      exact h.symm
    · rw [hg] at h
      exact h.symm

/-- **The square of the odd automorphism is not prescribed**: some bundle has an odd automorphism
that commutes with the action, but none of square one. -/
theorem exists_hasOddLinear_no_involution :
    ∃ (τ : EquivariantTwist) (P : GradedTwistedBundle τ (.trivial τ)), P.HasOddLinearAutomorphism ∧
      ∀ u : ∀ x, P.bundle.E x →ₗ[ℂ] P.bundle.E x,
        (∀ x v, u x (P.grading.toFun x v) = -P.grading.toFun x (u x v)) →
        (∀ (e : τ.extension.carrier) {x y : τ.space}
          (h : y = τ.act (τ.extension.ext.rightHom e) x) (v : P.bundle.E x),
          P.op e h (u x v) = u y (P.op e h v)) → ¬ ∀ x v, u x (u x v) = v := by
  refine ⟨_, quaternionicPlane, hasOddLinear_of_antilinear quaternionicLift rfl rfl
    eq_inl_or_eq_inl_mul _, fun u hg ha hu => ?_⟩
  let q : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := u PUnit.unit
  have h₁ : ∀ v, q (diagSign v) = -diagSign (q v) := hg PUnit.unit
  have h₂ : ∀ v, kramersOp ⟨1, -1⟩ (q v) = q (kramersOp ⟨1, -1⟩ v) :=
    ha quaternionicLift (x := PUnit.unit) (y := PUnit.unit) rfl
  have h₃ : ∀ v, q (q v) = v := hu PUnit.unit
  have h₄ : ∀ v, quaternionJ (q v) = q (quaternionJ v) := fun v => by
    simpa [kramersOp] using h₂ v
  have h₅ : diagSign ![1, 0] = ![1, 0] := by ext i; fin_cases i <;> simp [diagSign_apply]
  have h₆ := h₁ ![1, 0]
  rw [h₅] at h₆
  have h₇ : q ![1, 0] 0 = 0 := by
    have := congrFun h₆ 0
    simpa [diagSign_apply, self_eq_neg] using this
  have h₈ : q ![1, 0] = q ![1, 0] 1 • ![0, 1] := by
    ext i; fin_cases i <;> simp [h₇]
  have h₉ : (![0, 1] : Fin 2 → ℂ) = quaternionJ ![1, 0] := by
    ext i; fin_cases i <;> simp [quaternionJ]
  have h := congrFun (h₃ ![1, 0]) 0
  rw [h₈, map_smul, h₉, ← h₄] at h
  have h' := congrArg Complex.re h
  simp [quaternionJ, Complex.mul_re] at h'
  nlinarith [mul_self_nonneg (q ![1, 0] 1).re, mul_self_nonneg (q ![1, 0] 1).im]

/-! ### Reduced phases -/

section Phases

variable {d : ℕ} {σ : LatticeSymmetry d}

/-- **The universal property**: a function on gapped systems that is constant on homotopies,
additive on direct sums and zero on the systems whose graded Bloch bundle has an odd automorphism
factors through the group in one way. -/
theorem existsUnique_phases_hom {G : Type*} [AddCommGroup G] (f : GappedSystem σ → G)
    (hh : ∀ P Q : GappedSystem σ, P.Homotopic Q → f P = f Q)
    (hs : ∀ P Q R : GappedSystem σ, P.IsDirectSum Q R → f P = f Q + f R)
    (ho : ∀ (P : GappedSystem σ) (T : GradedTwistedBundle σ.twist (.trivial _)),
      P.IsBlochTransform T → T.HasOddLinearAutomorphism → f P = 0) :
    ∃! F : FreedMoorePhases σ →+ G, ∀ P, F (.mk P) = f P := by
  let F₀ : PhaseGroup σ →+ G := QuotientAddGroup.lift _ (FreeAbelianGroup.lift f) (by
    rw [AddSubgroup.closure_le]
    rintro _ (⟨P, Q, h, rfl⟩ | ⟨P, Q, R, h, rfl⟩)
    · simp [AddMonoidHom.mem_ker, hh P Q h]
    · simp [AddMonoidHom.mem_ker, hs P Q R h])
  have h₀ : ∀ P, F₀ (.mk P) = f P := fun P => FreeAbelianGroup.lift_apply_of f P
  let F : FreedMoorePhases σ →+ G := QuotientAddGroup.lift _ F₀ (by
    rw [oddSystemPhases, AddSubgroup.closure_le]
    rintro _ ⟨P, T, h, h', rfl⟩
    exact (h₀ P).trans (ho P T h h'))
  exact ⟨F, h₀, fun _ hF => FreedMoorePhases.hom_ext fun P => (hF P).trans (h₀ P).symm⟩

open FurtherTheory.BandInsulator in
/-- **The relations**: homotopic systems have one reduced phase, a direct sum has the sum of the
phases, and a system and its negative cancel. -/
theorem phases_relations (P : GappedSystem σ) :
    (∀ Q, P.Homotopic Q → FreedMoorePhases.mk P = .mk Q) ∧
    (∀ Q R, P.IsDirectSum Q R → FreedMoorePhases.mk P = .mk Q + .mk R) ∧
    ∃ (Q : GappedSystem σ) (u : P.system.space ≃ₗᵢ[ℂ] Q.system.space),
      (∀ v, Q.hamiltonian.op (u v) = -u (P.hamiltonian.op v)) ∧
        FreedMoorePhases.mk P + FreedMoorePhases.mk Q = 0 :=
  ⟨fun _ h => congrArg (QuotientAddGroup.mk' (oddSystemPhases σ)) (phase_mk_eq_of_homotopic h),
    fun _ _ h => congrArg (QuotientAddGroup.mk' (oddSystemPhases σ)) (phase_mk_sum h),
    ⟨_, negated P.hamiltonian⟩, LinearIsometryEquiv.refl ℂ _, fun _ => rfl,
    congrArg (FreedMoorePhases.ofPhasesModOdd σ) (mk_add_mk_negated P.hamiltonian)⟩

open FurtherTheory.BandInsulator in
/-- **Reduced phases are classes of systems**: two systems have one reduced phase exactly if a
homotopy joins them after augmentation by systems with an odd automorphism. -/
theorem phases_mk_eq_iff (P Q : GappedSystem σ) : FreedMoorePhases.mk P = FreedMoorePhases.mk Q ↔
    ∃ (O O' A B : GappedSystem σ) (T T' : GradedTwistedBundle σ.twist (.trivial _)),
      O.IsBlochTransform T ∧ T.HasOddLinearAutomorphism ∧ O'.IsBlochTransform T' ∧
      T'.HasOddLinearAutomorphism ∧ A.IsDirectSum P O ∧ B.IsDirectSum Q O' ∧ A.Homotopic B :=
  freedMoorePhases_mk_eq_mk_iff.trans
    ⟨fun ⟨O, O', A, B, hO, hO', h⟩ => ⟨O, O', A, B, _, _, O.isBlochTransform_bandGraded, hO,
      O'.isBlochTransform_bandGraded, hO', h⟩,
    fun ⟨O, O', A, B, _, _, hT, hO, hT', hO', h⟩ => ⟨O, O', A, B,
      (O.iso_of_isBlochTransform hT).hasOddLinearAutomorphism hO,
      (O'.iso_of_isBlochTransform hT').hasOddLinearAutomorphism hO', h⟩⟩

open FurtherTheory.BandInsulator in
/-- **A flat Hamiltonian that anticommutes with an admissible flat one has no reduced phase**,
whatever the signs: this is the trivial system of the classification by stable homotopy. -/
theorem mk_of_anticommuting (P : GappedSystem σ) (G : P.system.Hamiltonian)
    (hP : ∀ v, P.hamiltonian.op (P.hamiltonian.op v) = v) (hG : ∀ v, G.op (G.op v) = v)
    (h : ∀ v, G.op (P.hamiltonian.op v) = -P.hamiltonian.op (G.op v)) :
    FreedMoorePhases.mk P = 0 := by
  have hf : flatten P.hamiltonian = P.hamiltonian := hamiltonian_ext_field fun χ =>
    (field_ofField _ χ).trans (congrFun (BandFrame.IsSign.flatField_eq
      ⟨P.hamiltonian.isGapped_field.odd, P.hamiltonian.isGapped_field.herm, field_sq_of_op hP⟩) χ)
  exact FreedMoorePhases.mk_of_hasOddLinearAutomorphism P.isBlochTransform_bandGraded
    ((hasOddInvolution_iff_exists_anticommuting P P.isBlochTransform_bandGraded).2
      ⟨G, hG, hf.symm ▸ h⟩).hasOddLinearAutomorphism

open FurtherTheory.BandInsulator in
/-- **A flat Hamiltonian reversed by a unitary of square `-1` has no reduced phase**, if the unitary
commutes with the symmetries. -/
theorem mk_of_reversed (P : GappedSystem σ) (u : P.system.space ≃ₗᵢ[ℂ] P.system.space)
    (hP : ∀ v, P.hamiltonian.op (P.hamiltonian.op v) = v)
    (hg : ∀ g v, u (P.system.rep g v) = P.system.rep g (u v)) (huu : ∀ v, u (u v) = -v)
    (hu : ∀ v, u (P.hamiltonian.op v) = -P.hamiltonian.op (u v))
    (hU : ∃ U, σ.HasBlochSymbol 1 (P.system.inFrame u) U) : FreedMoorePhases.mk P = 0 := by
  obtain ⟨G, hG⟩ := exists_hamiltonian_of_isometry hP hg huu hu hU
  exact mk_of_anticommuting P G hP (fun v => by rw [hG, hG, hu, huu, map_neg, neg_neg, hP])
    fun v => by rw [hG, hG, hP, hu, map_neg, neg_neg, hP]

/-- **The levels over a momentum**: the number of those above zero less that of those below is
additive on reduced phases. -/
theorem exists_levelIndex (x : σ.twist.space) : ∃ f : FreedMoorePhases σ →+ ℂ,
    ∀ (P : GappedSystem σ) (T : GradedTwistedBundle σ.twist (.trivial _)), P.IsBlochTransform T →
      f (.mk P) = LinearMap.trace ℂ _ (T.grading.toFun x) := by
  obtain ⟨Φ, hΦ, -⟩ := FreedMoorePhases.existsUnique_addEquiv_blochTransform (σ := σ)
  let e := σ.twist.extension.ext.inl 1
  have he : σ.twist.extension.ext.rightHom e = 1 := σ.twist.extension.ext.rightHom_inl 1
  have hx : x = σ.twist.act (σ.twist.extension.ext.rightHom e) x := by rw [he, σ.twist.act_one]
  obtain ⟨χ, hχ⟩ := exists_linear_supertrace e hx (by rw [he, map_one])
  refine ⟨χ.comp Φ.toAddMonoidHom, fun P T hT => (congrArg χ (hΦ P T hT)).trans
    (hχ T _ fun v => ?_)⟩
  exact (((T.op_inl 1 hx _).trans (one_smul ℂ _))).symm

/-- At a point the parity of the number of levels is additive on reduced phases. -/
theorem exists_levelParity : ∀ {σ : LatticeSymmetry 0}, ∃ f : FreedMoorePhases σ →+ ZMod 2,
    ∀ P : GappedSystem σ, f (.mk P) = (Module.finrank ℂ P.system.space : ZMod 2) := by
  intro σ
  refine (existsUnique_phases_hom _ ?_ ?_ ?_).exists
  · rintro _ _ ⟨S, b, -, rfl, rfl⟩
    rfl
  · rintro P Q R ⟨e, -, -⟩
    have := point_space Q.system
    have := point_space R.system
    rw [(e.toLinearEquiv.trans (WithLp.linearEquiv 2 ℂ _)).finrank_eq, Module.finrank_prod]
    push_cast
    ring
  · rintro P T h ⟨q, -, -, hq, -⟩
    let χ : σ.twist.space := BrillouinTorus.ofAngles σ.basis 0
    have := fibre_finite T.toTwistedBundle χ
    rw [← finrank_bloch h χ, ZMod.natCast_eq_zero_iff_even]
    exact odd_even (T.grading.toFun χ) (T.grading.toFun_toFun χ) (q χ) (hq χ)

/-- A system with an odd number of levels at a point has a reduced phase other than zero. -/
theorem mk_ne_zero_of_odd {σ : LatticeSymmetry 0} (P : GappedSystem σ)
    (h : Odd (Module.finrank ℂ P.system.space)) : FreedMoorePhases.mk P ≠ 0 := fun h₀ => by
  obtain ⟨f, hf⟩ := exists_levelParity (σ := σ)
  have h₁ := hf P
  rw [h₀, map_zero, eq_comm, ZMod.natCast_eq_zero_iff_even] at h₁
  exact Nat.not_even_iff_odd.2 h h₁

/-- **A phase of infinite order**: a single band of class A, in every dimension. -/
theorem oneBand_nsmul_ne_zero (d n : ℕ) (hn : n ≠ 0) :
    n • FreedMoorePhases.mk (oneBand d) ≠ 0 := fun h => by
  obtain ⟨f, hf⟩ := exists_levelIndex (BrillouinTorus.ofAngles (classA d).basis 0 :
    (classA d).twist.space)
  have h₁ := congrArg f h
  rw [map_nsmul, map_zero, hf (oneBand d) _ (flatSystem_isBlochTransform emptyBand)] at h₁
  change n • LinearMap.trace ℂ (Fin 1 → ℂ) LinearMap.id = 0 at h₁
  rw [LinearMap.trace_id, Module.finrank_fin_fun] at h₁
  exact hn (by simpa using h₁)

/-- **Two Majorana modes paired with each other**, a system of class D at a point, have reduced
phase zero, but are not zero modulo homotopy and direct sums alone. -/
theorem pairedModes_mk : FreedMoorePhases.mk (flatSystem (d := 0) pairedModes) = 0 ∧
    PhaseGroup.mk (flatSystem (d := 0) pairedModes) ≠ 0 := by
  obtain ⟨hc, ho, ha⟩ := isOddMap_of_involution (d := 0) exchangedModes pairedModes swapTwo_pairTwo
  constructor
  · refine FreedMoorePhases.mk_of_hasOddLinearAutomorphism (flatSystem_isBlochTransform pairedModes)
      ⟨fun _ => .ofInvolutive exchangedModes.coordOp (coordOp_coordOp exchangedModes), hc, hc, ho,
        fun e {x y} h v => (ha e h v).trans ?_⟩
    exact (congrArg (· • _) (by simp)).trans (one_smul ℂ _)
  · intro h
    have h₁ := phase_levelNumber (flatSystem (d := 0) pairedModes)
    rw [h, map_zero] at h₁
    change 0 = ((Module.finrank ℂ ((classD 0).LatticeSpace 2) : ℕ) : ℤ) at h₁
    rw [finrank_latticeSpace] at h₁
    exact absurd h₁ (by decide)

/-- **Reduction forgets phases**: some system has reduced phase zero and is not zero modulo homotopy
and direct sums. -/
theorem exists_reducedPhase_ne_zero : ∃ (σ : LatticeSymmetry 0) (P : GappedSystem σ),
    FreedMoorePhases.mk P = 0 ∧ PhaseGroup.mk P ≠ 0 :=
  ⟨_, _, pairedModes_mk⟩

/-- **A chiral symmetry leaves no reduced phase**: if a unitary symmetry commutes with all others
and reverses the sign of the Hamiltonian, it is an odd automorphism of every graded Bloch bundle. -/
theorem subsingleton_phases_chiral (e : σ.extension.carrier)
    (hφ : σ.antiunitary (σ.extension.ext.rightHom e) = 1)
    (hc : σ.hamiltonian (σ.extension.ext.rightHom e) = -1) (he : ∀ g, e * g = g * e) :
    Subsingleton (FreedMoorePhases σ) := by
  have hx : ∀ χ : σ.Torus, χ = σ.momentumAct (σ.extension.ext.rightHom e) χ := fun χ => by
    refine DFunLike.ext _ _ fun n => ?_
    obtain ⟨g, hg⟩ := σ.extension.ext.rightHom_surjective n
    have h : e⁻¹ * g = g * e⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, he, mul_inv_cancel_right]
    rw [σ.momentumAct_apply, hφ, signAct, Units.val_one, zpow_one,
      show σ.conjTranslation (σ.extension.ext.rightHom e)⁻¹ n = n from
        Subtype.ext (mul_inv_eq_iff_eq_mul.2 (by rw [← hg, ← map_inv, ← map_mul, ← map_mul, h]))]
  have := subsingleton_of_hasOddLinear (hasOddLinear_of_central (τ := σ.twist) e hφ hc hx he)
  obtain ⟨Φ, -⟩ := FreedMoorePhases.existsUnique_addEquiv_blochTransform (σ := σ)
  exact Φ.toEquiv.subsingleton

/-- **Chiral insulators**: in every dimension all reduced phases of the class AIII are zero. -/
theorem subsingleton_phases_AIII (h : σ.IsProductWithClass .AIII) :
    Subsingleton (FreedMoorePhases σ) := by
  obtain ⟨q, -, hq, -⟩ := FreedMoorePhases.exists_phasesModOdd_hom σ
  obtain ⟨Φ, -⟩ := PhasesModOdd.exists_addEquiv_moduleClasses (σ := σ)
  have := LatticeSymmetry.subsingleton_moduleClasses_AIII h
  have := Φ.toEquiv.subsingleton
  exact hq.subsingleton

/-- **Planes**: the reduced phases are `ℤ × ℤ` for the class A, by the rank and the Chern number,
and `ℤ × ℤ/2` for the class AII, where the second invariant is that of quantum spin Hall insulators.
-/
theorem phases_plane {σ : LatticeSymmetry 2} :
    (σ.IsProductWithClass .A → Nonempty (FreedMoorePhases σ ≃+ ℤ × ℤ)) ∧
    (σ.IsProductWithClass (.real .AII) → Nonempty (FreedMoorePhases σ ≃+ ℤ × ZMod 2)) := by
  have key : ∀ L : CartanLabel, σ.IsProductWithClass L → L.symmetries ≤ hamiltonianSign.ker →
      Nonempty (FreedMoorePhases σ ≃+ KaroubiK σ.twist) := fun L h hL => by
    obtain ⟨p, -, -, -, -, hp, -⟩ := h
    have := Fintype.ofFinite (σ.twist.sym ⧸ σ.twist.kernel)
    obtain ⟨Φ, -⟩ := FreedMoorePhases.existsUnique_addEquiv_blochTransform (σ := σ)
    obtain ⟨κ, -⟩ := FreedMooreK.existsUnique_karoubiK_addEquiv (τ := σ.twist)
      (MonoidHom.ext fun g => (hp g).trans (hL (p g).2))
    exact ⟨Φ.trans κ⟩
  exact ⟨fun h => (key _ h bot_le).elim fun e => (karoubiK_plane.1 h).map e.trans,
    fun h => (key _ h (Subgroup.zpowers_le.2 (by decide))).elim fun e =>
      (karoubiK_plane.2 h).map e.trans⟩

end Phases

end AltlandZirnbauer.FreedMooreSanity

end
