import Canon.AlgebraicGeometry.FarguesFontaine.Newton
import Canon.AlgebraicGeometry.Group.Affine.Basic

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory TensorProduct PeriodSheaf
open scoped Isocrystal

set_option hygiene false in
local notation "L₀" => WittVector.FractionRing.frobeniusFixedField p k
set_option hygiene false in
local notation "𝕃" => CommAlgCat.of L₀ K(p, k)
set_option hygiene false in
local notation "𝔾" => AlgebraicTorus.weilRestrictionGm (F := L₀) L₀ ⋙ forget₂ CommGrpCat GrpCat
set_option hygiene false in
local notation "σ𝕃" => CommAlgCat.ofHom (WittVector.FractionRing.frobeniusAlgEquiv p k).toAlgHom

namespace AlgebraicGroup

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
  {G : CommAlgCat.{0} L₀ ⥤ GrpCat.{0}} {A C : Type} [CommRing A] [CommRing C] [Algebra L₀ A]
  [Algebra L₀ C] {θ : A →ₐ[L₀] C} {ξ : A} {B : Type} [CommRing B] [Algebra L₀ B]
  {σB : B ≃ₐ[L₀] B} {ι : K(p, k) →ₐ[L₀] B} {loc : B →ₐ[L₀] BdR (θ : A →+* C) ξ}
  {μ : 𝔾 ⟶ G} {hι : ∀ a, σB (ι a) = ι (φ(p, k) a)}

/-- Naturality of a cocharacter `µ` on points. -/
theorem cocharacter_natural {R S : CommAlgCat.{0} L₀} (f : R ⟶ S) (u : (𝔾).obj R) :
    (G.map f).hom ((μ.app R).hom u) = (μ.app S).hom (((𝔾).map f).hom u) := by
  have h := congrArg (fun φ : (𝔾).obj R ⟶ G.obj S => φ.hom u) (μ.naturality f)
  exact h.symm

/-- `lid : L₀ ⊗ R ≅ R` is natural in `R`. -/
theorem lid_map {R S : CommAlgCat.{0} L₀} (f : R ⟶ S) (y : L₀ ⊗[L₀] R) :
    Algebra.TensorProduct.lid L₀ S (Algebra.TensorProduct.map (AlgHom.id L₀ L₀) f.hom y) =
      f.hom (Algebra.TensorProduct.lid L₀ R y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a r =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.lid_tmul,
      map_smul]
  | add y z hy hz => simp only [map_add, hy, hz]

/-- `𝔾_m = (L₀ ⊗ -)ˣ` acting on `R ⊗ L₀` by the scalar `lid(g) ∈ Rˣ`. -/
def gmStdAct (R : CommAlgCat.{0} L₀) : (𝔾).obj R →* LinearMap.GeneralLinearGroup R (R ⊗[L₀] L₀) :=
  (Units.map (algebraMap R (Module.End R (R ⊗[L₀] L₀))).toMonoidHom).comp
    (Units.map (Algebra.TensorProduct.lid L₀ R).toMonoidHom)

/-- `gmStdAct` is the scalar action of `lid(g)`. -/
theorem gmStdAct_apply (R : CommAlgCat.{0} L₀) (g : (𝔾).obj R) (x : R ⊗[L₀] L₀) :
    (gmStdAct (p := p) (k := k) R g).1 x =
      Algebra.TensorProduct.lid L₀ R (Units.val (α := L₀ ⊗[L₀] R) g) • x :=
  rfl

/-- The standard representation of `𝔾_m` on `L₀` is faithful. -/
theorem gmStdAct_injective (R : CommAlgCat.{0} L₀) :
    Function.Injective (gmStdAct (p := p) (k := k) R) := by
  intro g g' h
  have h1 := congrArg (fun u : LinearMap.GeneralLinearGroup R (R ⊗[L₀] L₀) =>
    Algebra.TensorProduct.rid L₀ L₀ R (u.1 (1 ⊗ₜ 1))) h
  simp only [gmStdAct_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    Algebra.TensorProduct.rid_tmul, one_smul] at h1
  exact Units.val_injective ((Algebra.TensorProduct.lid L₀ R).injective h1)

/-- The standard representation of `𝔾_m = (L₀ ⊗ -)ˣ` on `L₀`. -/
def gmStdRep : Representation (𝔾 : CommAlgCat.{0} L₀ ⥤ GrpCat.{0}) L₀ where
  act := gmStdAct
  natural {R S} f g x := by
    rw [gmStdAct_apply, gmStdAct_apply]
    change Algebra.TensorProduct.lid L₀ S
      (Algebra.TensorProduct.map (AlgHom.id L₀ L₀) f.hom (Units.val (α := L₀ ⊗[L₀] R) g)) •
        _ = _
    rw [lid_map]
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero]
    | tmul a c =>
      simp only [TensorProduct.smul_tmul', LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
        smul_eq_mul, map_mul]
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]

/-- The trivial group functor over `L₀`. -/
abbrev trivG : CommAlgCat.{0} L₀ ⥤ GrpCat.{0} :=
  (Functor.const _).obj (GrpCat.of PUnit)

/-- The trivial cocharacter `t ↦ 1` of `G`. -/
def trivCochar : 𝔾 ⟶ G where
  app _ := GrpCat.ofHom 1
  naturality _ _ _ := by ext; simp

/-- `σ`-conjugacy classes are the orbits: `[b] = [d]` gives `d = h b σ(h)⁻¹`. -/
theorem exists_conj_of_mk_eq {b d : G.obj 𝕃}
    (hbd : (Quot.mk _ b : WittVector.KottwitzSet p k G) = Quot.mk _ d) :
    ∃ h : G.obj 𝕃, d = h * b * ((G.map σ𝕃).hom h)⁻¹ := by
  have hr := Quot.eqvGen_exact hbd
  clear hbd
  induction hr with
  | rel x y hxy => exact hxy
  | refl x => exact ⟨1, by rw [map_one, inv_one, one_mul, mul_one]⟩
  | symm x y _ ih =>
    obtain ⟨h, rfl⟩ := ih
    exact ⟨h⁻¹, by rw [map_inv, inv_inv]; group⟩
  | trans x y z _ _ ih₁ ih₂ =>
    obtain ⟨h₁, rfl⟩ := ih₁
    obtain ⟨h₂, rfl⟩ := ih₂
    exact ⟨h₂ * h₁, by rw [map_mul]; group⟩

/-- Degenerate: the base point `1 · G(B_dR⁺)` (`E(x) = E_1`) lies in `Gr^{[1]}`. -/
theorem one_mem_newtonStratum_one :
    (QuotientGroup.mk 1 : BdRAffineGrassmannian G (θ : A →+* C) ξ) ∈
      newtonStratum G θ ξ σB ι loc hι (Quot.mk _ 1) := by
  simp only [newtonStratum, Set.mem_ofPred_eq]
  exact ⟨1, 1, rfl, by rw [map_one, map_one, mul_one], by rw [map_one]⟩

/-- The strata are stable under `G(B^{σ = 1})` (which contains `G(ℚ_p)`): `E(e x) ≅ E(x)`. -/
theorem smul_mem_newtonStratum (e : G.obj (CommAlgCat.of L₀ B))
    (he : (G.map (CommAlgCat.ofHom σB.toAlgHom)).hom e = e) {β : WittVector.KottwitzSet p k G}
    {x : BdRAffineGrassmannian G (θ : A →+* C) ξ} (hx : x ∈ newtonStratum G θ ξ σB ι loc hι β) :
    (G.map (CommAlgCat.ofHom loc)).hom e • x ∈ newtonStratum G θ ξ σB ι loc hι β := by
  simp only [newtonStratum, Set.mem_ofPred_eq] at hx ⊢
  obtain ⟨b, c, hb, hc, rfl⟩ := hx
  refine ⟨b, e * c, hb, ?_, ?_⟩
  · simp only [map_mul, he, hc, mul_assoc]
  · simp only [map_mul, MulAction.Quotient.smul_mk, smul_eq_mul]

/-- A witness `c` for `b` (`σ_B(c) = c ι(b)`) gives the witness `c ι(g)⁻¹` for every
`σ`-conjugate `g b σ(g)⁻¹`, with the same point of `Gr_G` (`ι(L) ⊆ B_dR⁺` at `∞`, through `j`). -/
theorem exists_witness_of_conj (hι : ∀ a, σB (ι a) = ι (φ(p, k) a))
    (j : K(p, k) →ₐ[L₀] BdRPlus (θ : A →+* C))
    (hj : CommAlgCat.ofHom j ≫ bdRPlusToBdR L₀ (θ : A →+* C) ξ = CommAlgCat.ofHom (loc.comp ι))
    {b : G.obj 𝕃} {c : G.obj (CommAlgCat.of L₀ B)}
    (hc : (G.map (CommAlgCat.ofHom σB.toAlgHom)).hom c = c * (G.map (CommAlgCat.ofHom ι)).hom b)
    (g : G.obj 𝕃) :
    ∃ c' : G.obj (CommAlgCat.of L₀ B),
      (G.map (CommAlgCat.ofHom σB.toAlgHom)).hom c' =
        c' * (G.map (CommAlgCat.ofHom ι)).hom (g * b * ((G.map σ𝕃).hom g)⁻¹) ∧
      (QuotientGroup.mk ((G.map (CommAlgCat.ofHom loc)).hom c') :
        BdRAffineGrassmannian G (θ : A →+* C) ξ) =
        QuotientGroup.mk ((G.map (CommAlgCat.ofHom loc)).hom c) := by
  have hσι : CommAlgCat.ofHom ι ≫ CommAlgCat.ofHom σB.toAlgHom = σ𝕃 ≫ CommAlgCat.ofHom ι := by
    apply CommAlgCat.hom_ext
    ext a
    exact hι a
  have hσg : (G.map (CommAlgCat.ofHom σB.toAlgHom)).hom ((G.map (CommAlgCat.ofHom ι)).hom g) =
      (G.map (CommAlgCat.ofHom ι)).hom ((G.map σ𝕃).hom g) := by
    have h := congrArg (fun f => (G.map f).hom g) hσι
    simpa only [Functor.map_comp, GrpCat.hom_comp, MonoidHom.comp_apply] using h
  have hjg : (G.map (bdRPlusToBdR L₀ (θ : A →+* C) ξ)).hom ((G.map (CommAlgCat.ofHom j)).hom g) =
      (G.map (CommAlgCat.ofHom loc)).hom ((G.map (CommAlgCat.ofHom ι)).hom g) := by
    have h := congrArg (fun f => (G.map f).hom g) hj
    simpa only [Functor.map_comp, GrpCat.hom_comp, MonoidHom.comp_apply, CommAlgCat.ofHom_comp]
      using h
  refine ⟨c * ((G.map (CommAlgCat.ofHom ι)).hom g)⁻¹, ?_, ?_⟩
  · simp only [map_mul, map_inv, hc, hσg]
    group
  · simp only [map_mul, map_inv]
    exact QuotientGroup.mk_mul_of_mem _ (inv_mem (MonoidHom.mem_range.2 ⟨_, hjg⟩))

/-- If `x ∈ Gr^{[b]}`, then every representative `b'` of `[b]` has a witness: some `c'` with
`σ_B(c') = c' ι(b')` and `c' G(B_dR⁺) = x` (uses `hι`; `ι(L) ⊆ B_dR⁺` at `∞`, through `j`). -/
theorem exists_witness_of_mem_newtonStratum (j : K(p, k) →ₐ[L₀] BdRPlus (θ : A →+* C))
    (hj : CommAlgCat.ofHom j ≫ bdRPlusToBdR L₀ (θ : A →+* C) ξ = CommAlgCat.ofHom (loc.comp ι))
    {β : WittVector.KottwitzSet p k G} {x : BdRAffineGrassmannian G (θ : A →+* C) ξ}
    (hx : x ∈ newtonStratum G θ ξ σB ι loc hι β) {b' : G.obj 𝕃} (hb' : Quot.mk _ b' = β) :
    ∃ c' : G.obj (CommAlgCat.of L₀ B),
      (G.map (CommAlgCat.ofHom σB.toAlgHom)).hom c' = c' * (G.map (CommAlgCat.ofHom ι)).hom b' ∧
      (QuotientGroup.mk ((G.map (CommAlgCat.ofHom loc)).hom c') :
        BdRAffineGrassmannian G (θ : A →+* C) ξ) = x := by
  simp only [newtonStratum, Set.mem_ofPred_eq] at hx
  obtain ⟨b, c, hb, hc, rfl⟩ := hx
  obtain ⟨g, rfl⟩ := exists_conj_of_mk_eq (hb.trans hb'.symm)
  exact exists_witness_of_conj hι j hj hc g

/-- `E(µ(ξ)⁻¹ G(B_dR⁺)) ≅ E_{µ(p)⁻¹}` (for `GL₁`, `µ = id`: `O(1)`), witnessed by
`c = µ(t)⁻¹`: `σ(µ(t)⁻¹) = µ(t)⁻¹ µ(p)⁻¹` and `µ(t)⁻¹ = µ(ξ)⁻¹ µ(u)⁻¹`. -/
theorem inv_xi_mem_newtonStratum (t : (𝔾).obj (CommAlgCat.of L₀ B))
    (u : (𝔾).obj (CommAlgCat.of L₀ (BdRPlus (θ : A →+* C))))
    (ht : ((𝔾).map (CommAlgCat.ofHom σB.toAlgHom)).hom t =
      ((𝔾).map (CommAlgCat.ofHom ι)).hom gmPointP * t)
    (hloc : ((𝔾).map (CommAlgCat.ofHom loc)).hom t =
      ((𝔾).map (bdRPlusToBdR L₀ (θ : A →+* C) ξ)).hom u *
        (show (𝔾).obj (CommAlgCat.of L₀ (BdR (θ : A →+* C) ξ)) from xiUnit L₀ (θ : A →+* C) ξ)) :
    (QuotientGroup.mk ((μ.app (CommAlgCat.of L₀ (BdR (θ : A →+* C) ξ))).hom
      (xiUnit L₀ (θ : A →+* C) ξ))⁻¹ : BdRAffineGrassmannian G (θ : A →+* C) ξ) ∈
        newtonStratum G θ ξ σB ι loc hι (muOrdinaryElement G μ) := by
  simp only [newtonStratum, Set.mem_ofPred_eq]
  refine ⟨((μ.app 𝕃).hom gmPointP)⁻¹, ((μ.app _).hom t)⁻¹, rfl, ?_, ?_⟩
  · simp only [map_inv, cocharacter_natural, ht, map_mul, mul_inv_rev]
  · simp only [map_inv, cocharacter_natural, hloc, map_mul, mul_inv_rev]
    exact QuotientGroup.mk_mul_of_mem _
      (inv_mem (MonoidHom.mem_range.2 ⟨(μ.app _).hom u, cocharacter_natural _ _⟩))

/-- The base point `P_µ ∈ Fl_{G,µ}(C)` (`π_{G,µ}⁻¹(P_µ) = µ(ξ)⁻¹`) is µ-ordinary. -/
theorem one_mem_muOrdinaryLocus (t : (𝔾).obj (CommAlgCat.of L₀ B))
    (u : (𝔾).obj (CommAlgCat.of L₀ (BdRPlus (θ : A →+* C))))
    (ht : ((𝔾).map (CommAlgCat.ofHom σB.toAlgHom)).hom t =
      ((𝔾).map (CommAlgCat.ofHom ι)).hom gmPointP * t)
    (hloc : ((𝔾).map (CommAlgCat.ofHom loc)).hom t =
      ((𝔾).map (bdRPlusToBdR L₀ (θ : A →+* C) ξ)).hom u *
        (show (𝔾).obj (CommAlgCat.of L₀ (BdR (θ : A →+* C) ξ)) from xiUnit L₀ (θ : A →+* C) ξ)) :
    (QuotientGroup.mk 1 : G.obj (CommAlgCat.of L₀ C) ⧸ cocharacterParabolic μ (CommAlgCat.of L₀ C))
      ∈ muOrdinaryLocus G θ ξ σB ι loc μ hι := by
  simp only [muOrdinaryLocus, flagNewtonStratum, Set.mem_ofPred_eq]
  refine ⟨1, by rw [map_one], ?_⟩
  rw [map_one, one_mul]
  exact inv_xi_mem_newtonStratum t u ht hloc

/-- Degenerate: for the trivial cocharacter the µ-ordinary element is the trivial class `[1]`. -/
theorem muOrdinaryElement_trivCochar :
    muOrdinaryElement G (trivCochar (G := G)) = Quot.mk _ 1 := by
  change Quot.mk _ (1 : G.obj 𝕃)⁻¹ = _
  rw [inv_one]

/-- If `G(L)` acts on `V` by scalars, every class is basic. -/
theorem isBasic_of_smul {V : Type} [AddCommGroup V] [Module L₀ V] [FiniteDimensional L₀ V]
    (ρ : Representation G V)
    (hρ : ∀ R, Function.Injective (ρ.act R))
    (hsc : ∀ g : G.obj 𝕃, ∃ c : 𝕃, ∀ x : 𝕃 ⊗[L₀] V, (ρ.act 𝕃 g).1 x = c • x)
    (β : WittVector.KottwitzSet p k G) : β.IsBasic ρ hρ := by
  obtain ⟨b, rfl⟩ := Quot.exists_rep β
  refine ⟨b, rfl, fun _ g x hx => ?_⟩
  obtain ⟨c, hc⟩ := hsc g
  simp only [hc]
  exact Submodule.smul_mem _ c hx

/-- For the torus `𝔾_m` every class of `B(𝔾_m)` is basic (`G(L)` acts by scalars). -/
theorem isBasic_gm (β : WittVector.KottwitzSet p k 𝔾) :
    β.IsBasic (gmStdRep (p := p) (k := k)) (gmStdAct_injective (p := p) (k := k)) :=
  isBasic_of_smul (gmStdRep (p := p) (k := k)) (gmStdAct_injective (p := p) (k := k))
    (fun g => ⟨_, gmStdAct_apply 𝕃 g⟩) β

/-- Degenerate: for the trivial group every class is basic. -/
theorem isBasic_trivG {V : Type} [AddCommGroup V] [Module L₀ V] [FiniteDimensional L₀ V]
    (ρ : Representation (trivG (p := p) (k := k)) V) (hρ : ∀ R, Function.Injective (ρ.act R))
    (β : WittVector.KottwitzSet p k trivG) : β.IsBasic ρ hρ := by
  obtain ⟨b, rfl⟩ := Quot.exists_rep β
  refine ⟨b, rfl, fun _ g x hx => ?_⟩
  have hg : g = 1 := Subsingleton.elim (α := PUnit) g 1
  simp only [hg, map_one, Units.val_one, Module.End.one_apply]
  exact hx

/-- For `𝔾_m` with `µ = id`, the base point of `Fl` lies in the basic locus. -/
theorem one_mem_basicLocus_gm (t : (𝔾).obj (CommAlgCat.of L₀ B))
    (u : (𝔾).obj (CommAlgCat.of L₀ (BdRPlus (θ : A →+* C))))
    (ht : ((𝔾).map (CommAlgCat.ofHom σB.toAlgHom)).hom t =
      ((𝔾).map (CommAlgCat.ofHom ι)).hom gmPointP * t)
    (hloc : ((𝔾).map (CommAlgCat.ofHom loc)).hom t =
      ((𝔾).map (bdRPlusToBdR L₀ (θ : A →+* C) ξ)).hom u *
        (show (𝔾).obj (CommAlgCat.of L₀ (BdR (θ : A →+* C) ξ)) from xiUnit L₀ (θ : A →+* C) ξ)) :
    (QuotientGroup.mk 1 : (𝔾).obj (CommAlgCat.of L₀ C) ⧸
      cocharacterParabolic (𝟙 𝔾) (CommAlgCat.of L₀ C)) ∈
        basicLocus 𝔾 θ ξ σB ι loc (𝟙 𝔾) hι (gmStdRep (p := p) (k := k))
          (gmStdAct_injective (p := p) (k := k)) := by
  simp only [basicLocus, Set.mem_ofPred_eq]
  exact ⟨muOrdinaryElement 𝔾 (𝟙 𝔾), isBasic_gm _, one_mem_muOrdinaryLocus t u ht hloc⟩

/-- For a torus the µ-ordinary locus lies in the basic locus (the torus `𝔾_m`, `µ = id`). -/
theorem muOrdinaryLocus_subset_basicLocus_gm :
    muOrdinaryLocus 𝔾 θ ξ σB ι loc (𝟙 𝔾) hι ⊆
      basicLocus 𝔾 θ ξ σB ι loc (𝟙 𝔾) hι (gmStdRep (p := p) (k := k))
        (gmStdAct_injective (p := p) (k := k)) := fun y hy => by
  simp only [basicLocus, Set.mem_ofPred_eq]
  exact ⟨muOrdinaryElement 𝔾 (𝟙 𝔾), isBasic_gm _, hy⟩

/-- `σ ⊗ 1` on `L ⊗ V` intertwines `ρ(g)` and `ρ(σ(g))`. -/
theorem frobeniusBaseChange_act {V : Type} [AddCommGroup V] [Module L₀ V]
    (ρ : Representation G V) (g : G.obj 𝕃) (x : K(p, k) ⊗[L₀] V) :
    WittVector.FractionRing.frobeniusBaseChange p k V ((ρ.act 𝕃 g).1 x) =
      (ρ.act 𝕃 ((G.map σ𝕃).hom g)).1 (WittVector.FractionRing.frobeniusBaseChange p k V x) := by
  have h : ∀ y : K(p, k) ⊗[L₀] V, WittVector.FractionRing.frobeniusBaseChange p k V y =
      (σ𝕃).hom.toLinearMap.rTensor V y := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a v => rfl
    | add y z hy hz => simp only [map_add, hy, hz]
  rw [h, h, ρ.natural]

/-- An `L`-linear map of isocrystals commuting with `Φ` preserves slope subspaces. -/
theorem map_mem_slopeSubspace {N N' : Type} [AddCommGroup N] [WittVector.Isocrystal p k N]
    [AddCommGroup N'] [WittVector.Isocrystal p k N'] (f : N →ₗ[K(p, k)] N')
    (hf : ∀ y, (Φ(p, k) : N' ≃ᶠˡ[p, k] N') (f y) = f ((Φ(p, k) : N ≃ᶠˡ[p, k] N) y)) (s : ℚ)
    {x : N} (hx : x ∈ WittVector.Isocrystal.slopeSubspace p k N s) :
    f x ∈ WittVector.Isocrystal.slopeSubspace p k N' s := by
  set A := WittVector.Isocrystal.slopeOperator p k N s.num s.den
  set B := WittVector.Isocrystal.slopeOperator p k N' s.num s.den
  have hpow : ∀ (n : ℕ) (y : N), (Φ(p, k) : N' ≃ᶠˡ[p, k] N').toEquiv^[n] (f y) =
      f ((Φ(p, k) : N ≃ᶠˡ[p, k] N).toEquiv^[n] y) := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact hf _
  have hAB : ∀ y, B (f y) = f (A y) := fun y => by
    change ((p : K(p, k)) ^ (-s.num)) • (Φ(p, k) : N' ≃ᶠˡ[p, k] N').toEquiv^[s.den] (f y) =
      f (((p : K(p, k)) ^ (-s.num)) • (Φ(p, k) : N ≃ᶠˡ[p, k] N).toEquiv^[s.den] y)
    rw [hpow, f.map_smul]
  have hinv : ∀ y, B⁻¹ (f y) = f (A⁻¹ y) := fun y => by
    rw [Equiv.Perm.inv_eq_iff_eq, hAB]
    exact congrArg f (A.apply_symm_apply y).symm
  have hABz : ∀ (n : ℤ) y, (B ^ n) (f y) = f ((A ^ n) y) := fun n => by
    induction n using Int.induction_on with
    | zero => intro y; rfl
    | succ n ih =>
      intro y
      rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hAB, ih]
    | pred n ih =>
      intro y
      rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hinv, ih]
  let _ : Module (WittVector p k) N := Module.compHom _ (algebraMap (WittVector p k) K(p, k))
  let _ : Module (WittVector p k) N' := Module.compHom _ (algebraMap (WittVector p k) K(p, k))
  let fW : N →ₗ[WittVector p k] N' :=
    { toFun := f, map_add' := map_add f
      map_smul' := fun w y => f.map_smul (algebraMap (WittVector p k) K(p, k) w) y }
  induction hx using Submodule.span_induction with
  | mem v hv =>
    refine Submodule.subset_span ?_
    change (Submodule.span (WittVector p k) _).FG
    have hr : Set.range (fun n : ℤ => (B ^ n) (f v)) =
        fW '' Set.range (fun n : ℤ => (A ^ n) v) := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext fun n => hABz n v)
    rw [hr, Submodule.span_image]
    exact Submodule.FG.map _ hv
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul a y _ hy => rw [f.map_smul]; exact Submodule.smul_mem _ a hy

/-- `ρ(h)` carries the slope-`λ` subspace of `N_b(V)` into that of `N_{h b σ(h)⁻¹}(V)`. -/
theorem act_mem_slopeMorphism {V : Type} [AddCommGroup V] [Module L₀ V]
    (ρ : Representation G V) {b b' : G.obj 𝕃} (h : G.obj 𝕃)
    (hb : b' = h * b * ((G.map σ𝕃).hom h)⁻¹) (s : ℚ) {x : WittVector.IsocrystalOfElement b ρ}
    (hx : x ∈ WittVector.GIsocrystal.slopeMorphism b ρ s) :
    (show WittVector.IsocrystalOfElement b' ρ from (ρ.act 𝕃 h).1 x) ∈
      WittVector.GIsocrystal.slopeMorphism b' ρ s := by
  have hbh : b' * (G.map σ𝕃).hom h = h * b := by rw [hb, inv_mul_cancel_right]
  let f : WittVector.IsocrystalOfElement b ρ →ₗ[K(p, k)] WittVector.IsocrystalOfElement b' ρ :=
    (ρ.act 𝕃 h).1
  refine map_mem_slopeSubspace f (fun y => ?_) s hx
  change (ρ.act 𝕃 b').1 (WittVector.FractionRing.frobeniusBaseChange p k V ((ρ.act 𝕃 h).1 y)) =
    (ρ.act 𝕃 h).1 ((ρ.act 𝕃 b).1 (WittVector.FractionRing.frobeniusBaseChange p k V y))
  have e := congrArg (fun g => ((ρ.act 𝕃 g).1 : Module.End K(p, k) (K(p, k) ⊗[L₀] V))) hbh
  simp only [map_mul, Units.val_mul] at e
  rw [frobeniusBaseChange_act]
  exact LinearMap.congr_fun e _

/-- In `W(k)`, an element divisible by every power of `p` is `0`. -/
theorem eq_zero_of_forall_pow_dvd {a : WittVector p k} (h : ∀ i : ℕ, (p : WittVector p k) ^ i ∣ a) :
    a = 0 := by
  by_contra ha
  obtain ⟨m, u, rfl⟩ := WittVector.exists_eq_pow_p_mul' a ha
  have hp := WittVector.irreducible p (k := k)
  obtain ⟨c, hc⟩ := h (m + 1)
  rw [pow_succ, mul_assoc] at hc
  have hu := mul_left_cancel₀ (pow_ne_zero m hp.ne_zero) hc
  exact hp.not_isUnit (isUnit_of_mul_isUnit_left (hu ▸ u.isUnit))

/-- A finitely generated `W(k)`-submodule has a common denominator `p^m` under an
`L`-linear form. -/
theorem exists_pow_mul_isInteger {N : Type} [AddCommGroup N] [Module K(p, k) N]
    (π : N →ₗ[K(p, k)] K(p, k)) (S : Set N)
    (hS : letI : Module (WittVector p k) N := Module.compHom N (algebraMap (WittVector p k) K(p, k))
      (Submodule.span (WittVector p k) S).FG) :
    ∃ m : ℕ, ∀ s ∈ S, IsLocalization.IsInteger (WittVector p k) ((p : K(p, k)) ^ m * π s) := by
  classical
  let : Module (WittVector p k) N := Module.compHom N (algebraMap (WittVector p k) K(p, k))
  obtain ⟨t, ht⟩ := hS
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (WittVector p k)) (t.image π)
  have key : ∀ y ∈ Submodule.span (WittVector p k) (t : Set N),
      IsLocalization.IsInteger (WittVector p k) ((b : WittVector p k) • π y) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact hb _ (Finset.mem_image_of_mem _ hx)
    | zero => rw [map_zero, smul_zero]; exact IsLocalization.isInteger_zero
    | add x y _ _ hx hy => rw [map_add, smul_add]; exact IsLocalization.isInteger_add hx hy
    | smul a x _ hx =>
      have e : π (a • x) = algebraMap (WittVector p k) K(p, k) a * π x :=
        π.map_smul (algebraMap (WittVector p k) K(p, k) a) x
      have e' : (b : WittVector p k) • (algebraMap (WittVector p k) K(p, k) a * π x) =
          a • ((b : WittVector p k) • π x) := by
        simp only [Algebra.smul_def]; ring
      rw [e, e']
      exact IsLocalization.isInteger_smul hx
  obtain ⟨m, u, hbu⟩ :=
    WittVector.exists_eq_pow_p_mul' (b : WittVector p k) (nonZeroDivisors.coe_ne_zero b)
  refine ⟨m, fun s hs => ?_⟩
  have h1 := key s (by rw [ht]; exact Submodule.subset_span hs)
  have hu : algebraMap (WittVector p k) K(p, k) ((u⁻¹ : (WittVector p k)ˣ) : WittVector p k) *
      algebraMap (WittVector p k) K(p, k) (u : WittVector p k) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have e : (p : K(p, k)) ^ m * π s =
      ((u⁻¹ : (WittVector p k)ˣ) : WittVector p k) • ((b : WittVector p k) • π s) := by
    simp only [hbu, Algebra.smul_def, map_mul, map_pow, map_natCast]
    linear_combination (-((p : K(p, k)) ^ m * π s)) * hu
  rw [e]
  exact IsLocalization.isInteger_smul h1

/-- `σ` preserves `W(k) ⊆ L`. -/
theorem iterate_frobenius_isInteger (n : ℕ) {c : K(p, k)}
    (hc : IsLocalization.IsInteger (WittVector p k) c) :
    IsLocalization.IsInteger (WittVector p k) ((φ(p, k))^[n] c) := by
  induction n generalizing c with
  | zero => exact hc
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    refine ih ?_
    obtain ⟨w, rfl⟩ := hc
    exact ⟨WittVector.frobeniusEquiv p k w,
      (IsFractionRing.ringEquivOfRingEquiv_algebraMap (WittVector.frobeniusEquiv p k) w).symm⟩

/-- `σ^n(p^m y) = p^m σ^n(y)`. -/
theorem iterate_frobenius_pow_mul (n m : ℕ) (y : K(p, k)) :
    (φ(p, k))^[n] ((p : K(p, k)) ^ m * y) = (p : K(p, k)) ^ m * (φ(p, k))^[n] y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, map_mul, map_pow, map_natCast, ih]

/-- `G(L)`-stability of the slope subspaces of `N_b(V)` depends only on `[b]`. -/
theorem slope_stable_of_conj {V : Type} [AddCommGroup V] [Module L₀ V]
    (ρ : Representation G V) {b d h : G.obj 𝕃} (hh : d = h * b * ((G.map σ𝕃).hom h)⁻¹)
    (hst : ∀ (s : ℚ) (g : G.obj 𝕃) (x : WittVector.IsocrystalOfElement b ρ),
      x ∈ WittVector.GIsocrystal.slopeMorphism b ρ s →
        (show WittVector.IsocrystalOfElement b ρ from (ρ.act 𝕃 g).1 x) ∈
          WittVector.GIsocrystal.slopeMorphism b ρ s)
    (s : ℚ) (g : G.obj 𝕃) (x : WittVector.IsocrystalOfElement d ρ)
    (hx : x ∈ WittVector.GIsocrystal.slopeMorphism d ρ s) :
    (show WittVector.IsocrystalOfElement d ρ from (ρ.act 𝕃 g).1 x) ∈
      WittVector.GIsocrystal.slopeMorphism d ρ s := by
  subst hh
  have h1 := act_mem_slopeMorphism ρ h⁻¹ (b := h * b * ((G.map σ𝕃).hom h)⁻¹) (b' := b)
    (by rw [map_inv]; group) s hx
  have h2 := hst s (h⁻¹ * g * h) _ h1
  have h3 := act_mem_slopeMorphism ρ h (b := b) rfl s h2
  convert h3 using 1
  change (ρ.act 𝕃 g).1 x = (ρ.act 𝕃 h).1 ((ρ.act 𝕃 (h⁻¹ * g * h)).1 ((ρ.act 𝕃 h⁻¹).1 x))
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← Units.val_mul, ← Units.val_mul,
    ← map_mul, ← map_mul]
  congr 3
  group

/-- `GL₂ = GL_{L₀²}`, as a group functor over `L₀`. -/
abbrev gl2 : CommAlgCat.{0} L₀ ⥤ GrpCat.{0} := Module.generalLinearGroupFunctor L₀ (L₀ × L₀)

/-- Base change of endomorphisms commutes with `φ ⊗ 1`. -/
theorem baseChangeAlgHom_rTensor {F R S V : Type} [Field F] [CommRing R] [CommRing S]
    [Algebra F R] [Algebra F S] [AddCommGroup V] [Module F V] (φ : R →ₐ[F] S)
    (f : Module.End R (R ⊗[F] V)) (x : R ⊗[F] V) :
    Module.End.baseChangeAlgHom φ f (φ.toLinearMap.rTensor V x) =
      φ.toLinearMap.rTensor V (f x) := by
  have hsmul : ∀ (r : R) (y : R ⊗[F] V),
      φ.toLinearMap.rTensor V (r • y) = φ r • φ.toLinearMap.rTensor V y := by
    intro r y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a w => simp [smul_tmul']
    | add y z hy hz => rw [smul_add, map_add, map_add, hy, hz, smul_add]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r v =>
    have e : (r ⊗ₜ[F] v : R ⊗[F] V) = r • (1 ⊗ₜ v) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [e, f.map_smul, hsmul, hsmul]
    simp [Module.End.baseChangeAlgHom, smul_tmul']
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The standard representation of `GL₂` on `L₀²`. -/
def gl2StdRep : Representation (gl2 (p := p) (k := k)) (L₀ × L₀) where
  act R := MonoidHom.id (LinearMap.GeneralLinearGroup R (R ⊗[L₀] (L₀ × L₀)))
  natural f g x := baseChangeAlgHom_rTensor f.hom g.1 x

/-- `p ≠ 0` in `L₀`. -/
theorem natCast_p_ne_zero : (p : L₀) ≠ 0 := fun h =>
  WittVector.FractionRing.p_nonzero p k (by simpa using congrArg (fun x : L₀ => (x : K(p, k))) h)

/-- `diag(1, p) ∈ GL₂(L)`. -/
def gl2Diag : (gl2 (p := p) (k := k)).obj 𝕃 :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv K(p, k) (K(p, k) ⊗[L₀] (L₀ × L₀))).symm
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K(p, k) K(p, k))
      ((LinearEquiv.refl L₀ L₀).prodCongr
        (LinearEquiv.smulOfNeZero L₀ L₀ (p : L₀) natCast_p_ne_zero)))

/-- The swap `(u, v) ↦ (v, u)` in `GL₂(L)`. -/
def gl2Swap : (gl2 (p := p) (k := k)).obj 𝕃 :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv K(p, k) (K(p, k) ⊗[L₀] (L₀ × L₀))).symm
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K(p, k) K(p, k))
      (LinearEquiv.prodComm L₀ L₀ L₀))

/-- The second coordinate `L ⊗ L₀² → L`. -/
def gl2Snd : K(p, k) ⊗[L₀] (L₀ × L₀) →ₗ[K(p, k)] K(p, k) :=
  LinearMap.liftBaseChange K(p, k) ((Algebra.linearMap L₀ K(p, k)) ∘ₗ LinearMap.snd L₀ L₀ L₀)

set_option hygiene false in
local notation "N₂" =>
  WittVector.IsocrystalOfElement (G := gl2 (p := p) (k := k)) (gl2Diag (p := p) (k := k))
    (gl2StdRep (p := p) (k := k))
set_option hygiene false in
local notation "Φ₂" =>
  WittVector.GIsocrystal.frobeniusOfElement (G := gl2 (p := p) (k := k)) (gl2Diag (p := p) (k := k))
    (gl2StdRep (p := p) (k := k))
set_option hygiene false in
local notation "T₂" => WittVector.Isocrystal.slopeOperator p k N₂ (0 : ℚ).num (0 : ℚ).den

/-- `x₂` of `a ⊗ v` is `a v₂`. -/
theorem gl2Snd_tmul (a : K(p, k)) (v : L₀ × L₀) : gl2Snd (a ⊗ₜ v) = a * (v.2 : K(p, k)) := by
  rw [gl2Snd, LinearMap.liftBaseChange_tmul]
  rfl

/-- The Frobenius of `N_{diag(1, p)}` on pure tensors. -/
theorem frob_gl2Diag_tmul (a : K(p, k)) (v : L₀ × L₀) :
    Φ₂ (a ⊗ₜ v) =
      φ(p, k) a ⊗ₜ (v.1, (p : L₀) • v.2) :=
  rfl

/-- On `N_{diag(1, p)}`, the second coordinate of `Φ x` is `p σ(x₂)`. -/
theorem gl2Snd_frob (x : K(p, k) ⊗[L₀] (L₀ × L₀)) :
    gl2Snd (Φ₂ x) =
      (p : K(p, k)) * φ(p, k) (gl2Snd x) := by
  induction x using TensorProduct.induction_on with
  | zero =>
    rw [(WittVector.GIsocrystal.frobeniusOfElement _ _).map_zero, map_zero, map_zero, mul_zero]
  | tmul a v =>
    rw [frob_gl2Diag_tmul, gl2Snd_tmul, gl2Snd_tmul, map_mul]
    have hv : φ(p, k) (v.2 : K(p, k)) = v.2 := v.2.2
    rw [hv]
    change _ * ((p : K(p, k)) * _) = _
    ring
  | add x y hx hy =>
    rw [(WittVector.GIsocrystal.frobeniusOfElement _ _).map_add, map_add, hx, hy, map_add,
      map_add, mul_add]

/-- The slope-`0` operator of `N_{diag(1, p)}` is `Φ`. -/
theorem gl2Snd_slopeOperator_zero (y : N₂) :
    gl2Snd (T₂ y) = (p : K(p, k)) * φ(p, k) (gl2Snd y) := by
  change gl2Snd (((p : K(p, k)) ^ (-(0 : ℚ).num)) • (Φ₂).toEquiv^[(0 : ℚ).den] y) = _
  rw [Rat.num_zero, Rat.den_zero, neg_zero, zpow_zero, one_smul, Function.iterate_one]
  exact gl2Snd_frob y

/-- `(T^n y)₂ = p^n σ^n(y₂)` on `N_{diag(1, p)}`. -/
theorem gl2Snd_slopeOperator_zero_pow (n : ℕ) (y : N₂) :
    gl2Snd ((T₂ ^ (n : ℤ)) y) = (p : K(p, k)) ^ n * (φ(p, k))^[n] (gl2Snd y) := by
  induction n with
  | zero => rw [Nat.cast_zero, zpow_zero, Equiv.Perm.one_apply, pow_zero, one_mul]; rfl
  | succ n ih =>
    rw [Nat.cast_succ, add_comm, zpow_one_add, Equiv.Perm.mul_apply, gl2Snd_slopeOperator_zero,
      ih, map_mul, map_pow, map_natCast, ← Function.iterate_succ_apply' (φ(p, k)), pow_succ]
    ring

/-- A vector of `N_{diag(1, p)}` with bounded `Φ`-orbit has `x₂ = 0`. -/
theorem gl2Snd_eq_zero_of_fg (v : N₂)
    (hv : letI : Module (WittVector p k) N₂ :=
        Module.compHom _ (algebraMap (WittVector p k) K(p, k))
      (Submodule.span (WittVector p k) (Set.range fun n : ℤ => (T₂ ^ n) v)).FG) :
    gl2Snd v = 0 := by
  obtain ⟨m, hm⟩ := exists_pow_mul_isInteger (N := N₂) gl2Snd _ hv
  have key : ∀ i : ℕ, ∃ z : WittVector p k,
      gl2Snd v = algebraMap (WittVector p k) K(p, k) ((p : WittVector p k) ^ i * z) := by
    intro i
    have hw : (T₂ ^ ((m + i : ℕ) : ℤ)) ((T₂ ^ (-((m + i : ℕ) : ℤ))) v) = v := by
      rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply]
    have h2 := iterate_frobenius_isInteger (m + i) (hm _ ⟨-((m + i : ℕ) : ℤ), rfl⟩)
    rw [iterate_frobenius_pow_mul] at h2
    obtain ⟨z, hz⟩ := h2
    beta_reduce at hz
    refine ⟨z, ?_⟩
    rw [← hw, gl2Snd_slopeOperator_zero_pow, map_mul, map_pow, map_natCast, pow_add,
      mul_comm ((p : K(p, k)) ^ m), mul_assoc]
    exact congrArg ((p : K(p, k)) ^ i * ·) hz.symm
  obtain ⟨a, ha⟩ := key 0
  have hdiv : ∀ i : ℕ, (p : WittVector p k) ^ i ∣ (p : WittVector p k) ^ 0 * a := fun i => by
    obtain ⟨z, hz⟩ := key i
    exact ⟨z, IsFractionRing.injective (WittVector p k) K(p, k) (ha.symm.trans hz)⟩
  rw [ha, eq_zero_of_forall_pow_dvd hdiv, map_zero]

/-- The slope-`0` subspace of `N_{diag(1, p)}` lies in `x₂ = 0`. -/
theorem gl2Snd_eq_zero_of_mem_slope_zero {x : N₂}
    (hx : x ∈ WittVector.GIsocrystal.slopeMorphism (gl2Diag (p := p) (k := k))
      (gl2StdRep (p := p) (k := k)) 0) :
    gl2Snd x = 0 := by
  let π : N₂ →ₗ[K(p, k)] K(p, k) := gl2Snd
  change π x = 0
  induction hx using Submodule.span_induction with
  | mem v hv => exact gl2Snd_eq_zero_of_fg v hv
  | zero => exact map_zero π
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | smul a y _ hy => rw [map_smul, hy, smul_zero]

/-- A fixed vector of `p^{-r} Φ^s` lies in the slope-`r/s` subspace. -/
theorem mem_slopeSubspace_of_apply_eq {N : Type} [AddCommGroup N] [WittVector.Isocrystal p k N]
    (s : ℚ) {v : N} (hv : WittVector.Isocrystal.slopeOperator p k N s.num s.den v = v) :
    v ∈ WittVector.Isocrystal.slopeSubspace p k N s := by
  refine Submodule.subset_span ?_
  let _ : Module (WittVector p k) N := Module.compHom N (algebraMap (WittVector p k) K(p, k))
  change (Submodule.span (WittVector p k)
    (Set.range fun n : ℤ => (WittVector.Isocrystal.slopeOperator p k N s.num s.den ^ n) v)).FG
  have hr : Set.range (fun n : ℤ => (WittVector.Isocrystal.slopeOperator p k N s.num s.den ^ n) v) =
      {v} := by
    simp only [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hv, Set.range_const]
  rw [hr]
  exact Submodule.fg_span_singleton v

/-- `e₁ = 1 ⊗ (1, 0)` has slope `0` in `N_{diag(1, p)}`. -/
theorem e1_mem_slope_zero :
    ((1 : K(p, k)) ⊗ₜ[L₀] ((1 : L₀), (0 : L₀)) : N₂) ∈
      WittVector.GIsocrystal.slopeMorphism (gl2Diag (p := p) (k := k))
        (gl2StdRep (p := p) (k := k)) 0 := by
  let e₁ : N₂ := (1 : K(p, k)) ⊗ₜ[L₀] ((1 : L₀), (0 : L₀))
  refine mem_slopeSubspace_of_apply_eq (v := e₁) 0 ?_
  change ((p : K(p, k)) ^ (-(0 : ℚ).num)) • (Φ₂).toEquiv^[(0 : ℚ).den] e₁ = e₁
  rw [Rat.num_zero, Rat.den_zero, neg_zero, zpow_zero, one_smul, Function.iterate_one]
  change Φ₂ ((1 : K(p, k)) ⊗ₜ[L₀] ((1 : L₀), (0 : L₀))) = _
  rw [frob_gl2Diag_tmul, map_one, smul_zero]

/-- Non-instance: for `GL₂` with its standard representation the class of `diag(1, p)` is not
basic (its slope-`0` line `L e₁` is not `GL₂(L)`-stable). -/
theorem not_isBasic_gl2Diag :
    ¬ WittVector.KottwitzSet.IsBasic (gl2StdRep (p := p) (k := k)) (fun _ _ _ h => h)
      (Quot.mk _ gl2Diag) := by
  rintro ⟨b, hb, hst⟩
  obtain ⟨h, hh⟩ := exists_conj_of_mk_eq hb
  have h2 := gl2Snd_eq_zero_of_mem_slope_zero
    (slope_stable_of_conj gl2StdRep hh hst 0 gl2Swap _ e1_mem_slope_zero)
  change gl2Snd ((1 : K(p, k)) ⊗ₜ[L₀] ((0 : L₀), (1 : L₀))) = 0 at h2
  rw [gl2Snd_tmul] at h2
  simp at h2

end AlgebraicGroup
