import Canon.AlgebraicTopology.Spectrum.Equivariant.Wirthmuller
import Canon.AlgebraicTopology.Spectrum.Orthogonal.Basic
import Canon.AlgebraicTopology.Spectrum.Symmetric.LevelCofibration
import Mathlib.CategoryTheory.Action.Limits

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra OnePoint
open scoped Matrix

universe u

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ
local notation "𝕊" n:max => OnePoint (Fin n → ℝ)

namespace Action
variable (K : Type) [Group K] [TopologicalSpace K] [ContinuousMul K]

/-- The `K`-space `K/H × D`, `K` translating `K/H` (quotient topology), trivial on `D`.
See more: Schwede, Global homotopy theory, Definition 3.5.7.
Catalogue: ht-def-g-flat-orthogonal-g-spectrum. -/
def orbitCell (H : Subgroup K) (D : TopCat.{u}) : Action TopCat.{u} K where
  V := TopCat.of (ULift.{u} (K ⧸ H) × D)
  ρ :=
    { toFun k := TopCat.ofHom ⟨fun p => (ULift.up (k • p.1.down), p.2),
        (continuous_uliftUp.comp ((continuous_const_smul k).comp
          (continuous_uliftDown.comp continuous_fst))).prodMk continuous_snd⟩
      map_one' := TopCat.ext fun p => Prod.ext (ULift.ext _ _ (one_smul K p.1.down)) rfl
      map_mul' k k' := TopCat.ext fun p => Prod.ext (ULift.ext _ _ (mul_smul k k' p.1.down)) rfl }

/-- The cell `K/H × f : K/H × D ⟶ K/H × E`.
See more: Schwede, Global homotopy theory, Definition 3.5.7.
Catalogue: ht-def-g-flat-orthogonal-g-spectrum. -/
def orbitCellMap (H : Subgroup K) {D E : TopCat.{u}} (f : D ⟶ E) :
    orbitCell K H D ⟶ orbitCell K H E where
  hom := TopCat.ofHom ⟨fun p => (p.1, f p.2), continuous_fst.prodMk (f.hom.continuous.comp
    continuous_snd)⟩
  comm _ := TopCat.ext fun _ => rfl

/-- `K`-cofibrations of `K`-spaces (`K = G × O(m)`): retracts of relative cell complexes with cells
`K/H × ∂Dⁿ ⟶ K/H × Dⁿ`, `H` a closed subgroup, `K/H` with the quotient topology.
See more: Schwede, Global homotopy theory, Definition 3.5.7.
Catalogue: ht-def-g-flat-orthogonal-g-spectrum. -/
def closedCellCofibrations : MorphismProperty (Action TopCat.{u} K) :=
  MorphismProperty.retracts fun _ _ f => IsRelativeCellComplex.{u, u}
    (fun c : {H : Subgroup K // IsClosed (H : Set K)} × ℕ =>
      orbitCellMap K c.1.1 (TopCat.diskBoundaryInclusion.{u} c.2)) f

end Action

namespace OrthogonalSpectrum
variable {G : Type} [Group G]

/-- Evaluation `ev_{G,V} : Sp → GT_*`, `X ↦ X(V) = X n` with `g` acting by `X(ρ g)`.
See more: Schwede, Global homotopy theory, Construction 4.1.23, (4.1.24).
Catalogue: ht-con-semifree-orthogonal-spectrum-generated-by-a-based-g-space. -/
def levelGSpace {n : ℕ} (ρ : G →* O(n)) :
    OrthogonalSpectrum.{u} ⥤ Under (𝟙_ (Action TopCat.{u} G)) where
  obj X := Under.mk (Y := ⟨TopCat.of (X.X n),
      { toFun g := TopCat.ofHom ⟨X.act n (ρ g),
          (X.continuous_act n).comp (continuous_const.prodMk continuous_id)⟩
        map_one' := TopCat.ext fun x => by
          show X.act n (ρ 1) x = x
          rw [map_one]; exact X.act_one n x
        map_mul' g h := TopCat.ext fun x => by
          show X.act n (ρ (g * h)) x = X.act n (ρ g) (X.act n (ρ h) x)
          rw [map_mul]; exact X.act_mul n _ _ x }⟩)
    { hom := TopCat.ofHom (ContinuousMap.const _ (X.base n))
      comm := fun g => TopCat.ext fun _ => (X.act_base n (ρ g)).symm }
  map φ := Under.homMk
    { hom := TopCat.ofHom ⟨φ.f n, φ.continuous_f n⟩
      comm := fun g => TopCat.ext fun x => φ.f_act n (ρ g) x }
    (Action.Hom.ext (TopCat.ext fun _ => φ.f_base n))

/-- The semifree orthogonal spectrum functor `F_{G,V} : GT_* → Sp`, left adjoint of `ev_{G,V}`;
`F_{G,V}A = O(V, -) ∧_G A`.
See more: Schwede, Global homotopy theory, Construction 4.1.23, (4.1.24).
Catalogue: ht-con-semifree-orthogonal-spectrum-generated-by-a-based-g-space. -/
noncomputable def semifreeLeftAdjoint {n : ℕ} (ρ : G →* O(n)) [(levelGSpace.{u} ρ).IsRightAdjoint] :
    Under (𝟙_ (Action TopCat.{u} G)) ⥤ OrthogonalSpectrum.{u} :=
  (levelGSpace ρ).leftAdjoint

/-- The free functor `G_m : O(m)T_* → Sp`, `G_m A = O(ℝᵐ, -) ∧_{O(m)} A`, left adjoint of
evaluation at `ℝᵐ` (with its `O(m)`-action): `F_{O(m),ℝᵐ}`.
See more: Schwede, Global homotopy theory, §3.5, p. 337, prose.
Catalogue: ht-con-free-orthogonal-spectrum-functor-g-m-on-a-based-o-m-space. -/
noncomputable def semifreeO (m : ℕ) [(levelGSpace.{u} (MonoidHom.id O(m))).IsRightAdjoint] :
    Under (𝟙_ (Action TopCat.{u} O(m))) ⥤ OrthogonalSpectrum.{u} :=
  semifreeLeftAdjoint (MonoidHom.id O(m))

/-- The representation sphere `Sⱽ = (ℝⁿ)⁺`, based at `∞`, `g` acting by `ρ g`.
See more: Schwede, Global homotopy theory, §4.1, (4.1.28).
Catalogue: ht-con-restriction-morphism-lambda-g-v-w-between-free-orthogonal-sp. -/
noncomputable def repSphere {n : ℕ} (ρ : G →* O(n)) : Under (𝟙_ (Action TopCat.{u} G)) :=
  Under.mk (Y := ⟨TopCat.of (ULift.{u} (𝕊 n)),
      { toFun g := TopCat.ofHom ⟨fun w => ULift.up
            (OnePoint.map (ρ g : Matrix (Fin n) (Fin n) ℝ).mulVec w.down),
          continuous_uliftUp.comp ((Homeomorph.onePointCongr (LinearEquiv.toContinuousLinearEquiv
            (Matrix.UnitaryGroup.toLinearEquiv (ρ g))).toHomeomorph).continuous.comp
              continuous_uliftDown)⟩
        map_one' := TopCat.ext fun ⟨w⟩ => ULift.ext _ _ (by
          induction w using OnePoint.rec with
          | infty => rfl
          | coe v =>
            change (OnePoint.some (((ρ 1 : O(n)) : Matrix (Fin n) (Fin n) ℝ) *ᵥ v)) =
              OnePoint.some v
            rw [map_one, OneMemClass.coe_one, Matrix.one_mulVec])
        map_mul' g h := TopCat.ext fun ⟨w⟩ => ULift.ext _ _ (by
          induction w using OnePoint.rec with
          | infty => rfl
          | coe v =>
            change OnePoint.some (((ρ (g * h) : O(n)) : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) =
              OnePoint.some (((ρ g : O(n)) : Matrix (Fin n) (Fin n) ℝ) *ᵥ
                (((ρ h : O(n)) : Matrix (Fin n) (Fin n) ℝ) *ᵥ v))
            rw [map_mul, Submonoid.coe_mul, Matrix.mulVec_mulVec]) }⟩)
    { hom := TopCat.ofHom (ContinuousMap.const _ (ULift.up ∞))
      comm := fun _ => TopCat.ext fun _ => rfl }

/-- The restriction morphism `λ_{G,V,W} : F_{G,W⊕V} Sⱽ → F_{G,W} = F_{G,W} S⁰`, adjoint to the
`G`-map `Sⱽ → F_{G,W}(W ⊕ V)`, `v ↦ σ^op(x₀ ∧ v) = [(0, v), i]` (`x₀` the generator in level `W`,
`i : W → W ⊕ V`); `ρ` is the block sum `ρW ⊕ ρV` (`hρ`).
See more: Schwede, Global homotopy theory, §4.1, (4.1.28).
Catalogue: ht-con-restriction-morphism-lambda-g-v-w-between-free-orthogonal-sp. -/
noncomputable def restrictionMorphism {n p k : ℕ} (ρW : G →* O(n)) (ρV : G →* O(p))
    (ρ : G →* O(k)) (h : n + p = k) (hρ : ∀ g, (ρ g : Matrix (Fin k) (Fin k) ℝ) =
      Matrix.reindex (finSumFinEquiv.trans (finCongr h)) (finSumFinEquiv.trans (finCongr h))
        (Matrix.fromBlocks (ρW g).1 0 0 (ρV g).1))
    [(levelGSpace.{u} ρ).IsRightAdjoint] [(levelGSpace.{u} ρW).IsRightAdjoint] :
    (semifreeLeftAdjoint ρ).obj (repSphere.{u} ρV) ⟶ (semifreeLeftAdjoint ρW).obj (repSphere.{u} (1 : G →* O(0))) :=
  let F := (semifreeLeftAdjoint ρW).obj (repSphere.{u} (1 : G →* O(0)))
  let η := (Adjunction.ofIsRightAdjoint (levelGSpace.{u} ρW)).unit.app (repSphere (1 : G →* O(0)))
  let x₀ : F.X n := η.right.hom (ULift.up ((0 : Fin 0 → ℝ) : 𝕊 0))
  have hx₀ : ∀ g, F.act n (ρW g) x₀ = x₀ := fun g =>
    (ConcreteCategory.congr_hom (η.right.comm g) (ULift.up ((0 : Fin 0 → ℝ) : 𝕊 0))).symm.trans
      (congrArg (fun w => η.right.hom w)
        (ULift.ext _ _ (congrArg OnePoint.some (Subsingleton.elim _ _))))
  ((Adjunction.ofIsRightAdjoint (levelGSpace.{u} ρ)).homEquiv _ _).symm <| Under.homMk
    { hom := TopCat.ofHom ⟨fun w => F.σ n p k h x₀ w.down,
        (F.continuous_σ n p k h).comp (continuous_const.prodMk continuous_uliftDown)⟩
      comm := fun g => TopCat.ext fun w => by
        change F.σ n p k h x₀ (OnePoint.map (ρV g : Matrix (Fin p) (Fin p) ℝ).mulVec w.down) =
          F.act k (ρ g) (F.σ n p k h x₀ w.down)
        rw [← F.σ_equivariant n p k h (ρW g) (ρV g) (ρ g) (hρ g), hx₀] }
    (Action.Hom.ext (TopCat.ext fun _ => F.σ_infty n p k h x₀))

/-- `L_{G,V}(ℝⁿ) = L(V, ℝⁿ)/G`, isometric embeddings `M` (`Mᴴ M = 1`) modulo `M ∼ M ρ(g)`.
See more: Schwede, Global homotopy theory, p. 363, prose ('untwisting isomorphism').
Catalogue: ht-con-untwisting-isomorphism-f-g-v-s-v-sigma-infty-l-g-v. -/
abbrev embOrbits {k : ℕ} (ρ : G →* O(k)) (n : ℕ) : Type :=
  Quot fun M N : {M : Matrix (Fin n) (Fin k) ℝ // Mᴴ * M = 1} =>
    ∃ g, N.1 = M.1 * (ρ g : Matrix (Fin k) (Fin k) ℝ)

/-- `Σ^∞_+ L_{G,V}`, pinned: level `n` is `Sⁿ ∧ (L(V, ℝⁿ)/G)₊` through `pt n w [φ] = w ∧ [φ]`
(bijective, quotient topology), `A · (w ∧ [φ]) = Aw ∧ [Aφ]`, `σ^op(w ∧ [φ], v) = (w, v) ∧ [ιφ]`.
See more: Schwede, Global homotopy theory, p. 363, prose ('untwisting isomorphism').
Catalogue: ht-con-untwisting-isomorphism-f-g-v-s-v-sigma-infty-l-g-v. -/
structure SemifreeSuspension {k : ℕ} (ρ : G →* O(k)) where
  spectrum : OrthogonalSpectrum.{u}
  pt : ∀ n, 𝕊 n → embOrbits ρ n → spectrum.X n
  continuous_pt : ∀ n, Continuous fun q : 𝕊 n × embOrbits ρ n => pt n q.1 q.2
  pt_infty : ∀ n c, pt n ∞ c = spectrum.base n
  bijective : ∀ n, Function.Bijective fun q : Option ((Fin n → ℝ) × embOrbits ρ n) =>
    q.elim (spectrum.base n) fun r => pt n r.1 r.2
  isQuotientMap : ∀ n, Topology.IsQuotientMap fun q : 𝕊 n × (embOrbits ρ n ⊕ Unit) =>
    Sum.elim (pt n q.1) (fun _ => spectrum.base n) q.2
  act_pt : ∀ n (A : O(n)) w (M N : {M : Matrix (Fin n) (Fin k) ℝ // Mᴴ * M = 1}),
    N.1 = (A : Matrix (Fin n) (Fin n) ℝ) * M.1 → spectrum.act n A (pt n w (Quot.mk _ M)) =
      pt n (OnePoint.map (A : Matrix (Fin n) (Fin n) ℝ).mulVec w) (Quot.mk _ N)
  σ_pt : ∀ n p l (h : n + p = l) (w : Fin n → ℝ) (v : Fin p → ℝ)
    (M : {M : Matrix (Fin n) (Fin k) ℝ // Mᴴ * M = 1})
    (N : {M : Matrix (Fin l) (Fin k) ℝ // Mᴴ * M = 1}),
    (∀ i j, N.1 (Fin.cast h (Fin.castAdd p i)) j = M.1 i j) →
    (∀ i j, N.1 (Fin.cast h (Fin.natAdd n i)) j = 0) →
    spectrum.σ n p l h (pt n w (Quot.mk _ M)) v =
      pt l ((Fin.append w v ∘ Fin.cast h.symm : Fin l → ℝ) : 𝕊 l) (Quot.mk _ N)

/-- See more: Schwede, Global homotopy theory, p. 363, prose ('untwisting isomorphism').
Catalogue: ht-con-untwisting-isomorphism-f-g-v-s-v-sigma-infty-l-g-v. -/
noncomputable def SemifreeSuspension.untwisting {k : ℕ} {ρ : G →* O(k)}
    (S : SemifreeSuspension.{u} ρ) [(levelGSpace.{u} ρ).IsRightAdjoint] :
    (semifreeLeftAdjoint ρ).obj (repSphere.{u} ρ) ⟶ S.spectrum :=
  let I : {M : Matrix (Fin k) (Fin k) ℝ // Mᴴ * M = 1} :=
    ⟨1, by rw [Matrix.conjTranspose_one, Matrix.one_mul]⟩
  ((Adjunction.ofIsRightAdjoint (levelGSpace.{u} ρ)).homEquiv _ _).symm <| Under.homMk
    { hom := TopCat.ofHom ⟨fun w => S.pt k w.down (Quot.mk _ I),
        (S.continuous_pt k).comp (continuous_uliftDown.prodMk continuous_const)⟩
      comm := fun g => TopCat.ext fun w => by
        change S.pt k (OnePoint.map (ρ g : Matrix (Fin k) (Fin k) ℝ).mulVec w.down) (Quot.mk _ I) =
          S.spectrum.act k (ρ g) (S.pt k w.down (Quot.mk _ I))
        rw [S.act_pt k (ρ g) w.down I ⟨(ρ g : Matrix (Fin k) (Fin k) ℝ),
          Matrix.mem_unitaryGroup_iff'.1 (ρ g).2⟩ (mul_one _).symm]
        exact congrArg (S.pt k _) (Quot.sound ⟨g, (one_mul _).symm⟩) }
    (Action.Hom.ext (TopCat.ext fun _ => S.pt_infty k _))

/-- A morphism `X_{<m} → Y_{<m}` of `m`-truncated orthogonal spectra (levels `k < m`).
See more: Schwede, Global homotopy theory, Construction 3.5.6.
Catalogue: ht-con-skeletal-filtration-of-a-spectrum. -/
structure TruncHom (m : ℕ) (X Y : OrthogonalSpectrum.{u}) where
  f : ∀ k, k < m → X.X k → Y.X k
  continuous_f : ∀ k hk, Continuous (f k hk)
  f_base : ∀ k hk, f k hk (X.base k) = Y.base k
  f_act : ∀ k hk A x, f k hk (X.act k A x) = Y.act k A (f k hk x)
  f_σ : ∀ n p k h (hk : k < m) x v, f k hk (X.σ n p k h x v) = Y.σ n p k h (f n (by omega) x) v

/-- The identity `X_{<m} → X_{<m}`.
See more: Schwede, Global homotopy theory, Construction 3.5.6.
Catalogue: ht-con-skeletal-filtration-of-a-spectrum. -/
def TruncHom.id (m : ℕ) (X : OrthogonalSpectrum.{u}) : TruncHom m X X :=
  ⟨fun _ _ x => x, fun _ _ => continuous_id, fun _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ => rfl⟩

/-- Precomposition of a truncated morphism with `φ : W ⟶ X`.
See more: Schwede, Global homotopy theory, Construction 3.5.6.
Catalogue: ht-con-skeletal-filtration-of-a-spectrum. -/
def TruncHom.precomp {m : ℕ} {W X Y : OrthogonalSpectrum.{u}} (φ : W ⟶ X) (t : TruncHom m X Y) :
    TruncHom m W Y :=
  ⟨fun k hk => t.f k hk ∘ φ.f k, fun k hk => (t.continuous_f k hk).comp (φ.continuous_f k),
    fun k hk => by simp only [Function.comp_apply, φ.f_base, t.f_base],
    fun k hk A x => by simp only [Function.comp_apply, φ.f_act, t.f_act],
    fun n p k h hk x v => by simp only [Function.comp_apply, φ.f_σ, t.f_σ]⟩

/-- `Y ↦ {X_{<m} → Y_{<m}}`, by postcomposition; `sk_{m-1}X` corepresents it.
See more: Schwede, Global homotopy theory, Construction 3.5.6.
Catalogue: ht-con-skeletal-filtration-of-a-spectrum. -/
def truncHoms (m : ℕ) (X : OrthogonalSpectrum.{u}) : OrthogonalSpectrum.{u} ⥤ Type u where
  obj Y := TruncHom m X Y
  map φ := TypeCat.ofHom fun t => ⟨fun k hk => φ.f k ∘ t.f k hk,
    fun k hk => (φ.continuous_f k).comp (t.continuous_f k hk),
    fun k hk => by simp only [Function.comp_apply, t.f_base, φ.f_base],
    fun k hk A x => by simp only [Function.comp_apply, t.f_act, φ.f_act],
    fun n p k h hk x v => by simp only [Function.comp_apply, t.f_σ, φ.f_σ]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `X ↦ X(ℝᵐ)` as an `O(m)`-space.
See more: Schwede, Global homotopy theory, Construction 3.5.6.
Catalogue: ht-con-skeletal-filtration-of-a-spectrum. -/
def levelAction (m : ℕ) : OrthogonalSpectrum.{u} ⥤ Action TopCat.{u} O(m) :=
  levelGSpace (MonoidHom.id O(m)) ⋙ Under.forget _

/-- Level `m` of an orthogonal `G`-spectrum as a `(G × O(m))`-space, `(g, A) ↦ A ∘ X(g)`.
See more: Schwede, Global homotopy theory, Definition 3.5.7.
Catalogue: ht-def-g-flat-orthogonal-g-spectrum. -/
def levelGAction (m : ℕ) : Action OrthogonalSpectrum.{u} G ⥤ Action TopCat.{u} (G × O(m)) where
  obj X := ⟨TopCat.of (X.V.X m),
    { toFun q := TopCat.ofHom ⟨fun x => X.V.act m q.2 ((X.ρ q.1).f m x),
        ((X.V.continuous_act m).comp (continuous_const.prodMk continuous_id)).comp
          ((X.ρ q.1).continuous_f m)⟩
      map_one' := TopCat.ext fun x => by
        show X.V.act m 1 ((X.ρ 1).f m x) = x
        rw [map_one]; exact X.V.act_one m x
      map_mul' q q' := TopCat.ext fun x => by
        show X.V.act m (q.2 * q'.2) ((X.ρ (q.1 * q'.1)).f m x) =
          X.V.act m q.2 ((X.ρ q.1).f m (X.V.act m q'.2 ((X.ρ q'.1).f m x)))
        rw [map_mul, X.V.act_mul, (X.ρ q.1).f_act]; rfl }⟩
  map {X Y} φ := ⟨TopCat.ofHom ⟨φ.hom.f m, φ.hom.continuous_f m⟩, fun q => TopCat.ext fun x => by
    show φ.hom.f m (X.V.act m q.2 ((X.ρ q.1).f m x)) = _
    rw [φ.hom.f_act]
    exact congrArg (Y.V.act m q.2)
      (congrArg (fun ψ => MatrixGroupSpectrum.Hom.f ψ m x) (φ.comm q.1))⟩

variable (m : ℕ) [∀ (m : ℕ) (X : OrthogonalSpectrum.{u}), (truncHoms m X).IsCorepresentable]

/-- The skeleton `sk_{m-1}X = l_{m-1}(X_{<m})`, functorial in `X`: the spectrum corepresenting
truncated maps `X_{<m} → Y_{<m}`; `skeleton 0 X = sk_{-1}X = ∗`.
See more: Schwede, Global homotopy theory, Construction 3.5.6.
Catalogue: ht-con-skeletal-filtration-of-a-spectrum. -/
noncomputable def skeleton : OrthogonalSpectrum.{u} ⥤ OrthogonalSpectrum.{u} where
  obj X := (truncHoms m X).coreprX
  map {X Y} φ := (truncHoms m X).corepresentableBy.homEquiv.symm
    ((truncHoms m Y).coreprx.precomp φ)
  map_id X := (truncHoms m X).corepresentableBy.homEquiv.symm_apply_apply (𝟙 _)
  map_comp {X Y Z} φ ψ := by
    have h : (truncHoms m Y).map ((truncHoms m Y).corepresentableBy.homEquiv.symm
        ((truncHoms m Z).coreprx.precomp ψ)) (truncHoms m Y).coreprx =
          (truncHoms m Z).coreprx.precomp ψ :=
      ((truncHoms m Y).corepresentableBy.homEquiv_eq _).symm.trans (Equiv.apply_symm_apply _ _)
    exact (congrArg (truncHoms m X).corepresentableBy.homEquiv.symm
      (congrArg (TruncHom.precomp φ) h).symm).trans
        ((truncHoms m X).corepresentableBy.homEquiv_symm_comp ((truncHoms m Y).coreprx.precomp φ)
          ((truncHoms m Y).corepresentableBy.homEquiv.symm
            ((truncHoms m Z).coreprx.precomp ψ))).symm

/-- The morphism `i_{m-1} : sk_{m-1}X → X`, corresponding to the identity of `X_{<m}` (counit).
See more: Schwede, Global homotopy theory, Construction 3.5.6.
Catalogue: ht-con-skeletal-filtration-of-a-spectrum. -/
noncomputable def skeletonι : skeleton m ⟶ 𝟭 OrthogonalSpectrum.{u} where
  app X := (truncHoms m X).corepresentableBy.homEquiv.symm (TruncHom.id m X)
  naturality {X Y} φ := by
    have h : (truncHoms m Y).map ((truncHoms m Y).corepresentableBy.homEquiv.symm
        (TruncHom.id m Y)) (truncHoms m Y).coreprx = TruncHom.id m Y :=
      ((truncHoms m Y).corepresentableBy.homEquiv_eq _).symm.trans (Equiv.apply_symm_apply _ _)
    exact ((truncHoms m X).corepresentableBy.homEquiv_symm_comp ((truncHoms m Y).coreprx.precomp φ)
      ((truncHoms m Y).corepresentableBy.homEquiv.symm (TruncHom.id m Y))).trans
        ((congrArg (fun t => (truncHoms m X).corepresentableBy.homEquiv.symm
          (TruncHom.precomp φ t)) h).trans
          ((truncHoms m X).corepresentableBy.homEquiv_symm_comp (TruncHom.id m X) φ).symm)

/-- The morphism `j_m : sk_{m-1}X → sk_m X`, restricting the universal truncated map of `sk_m X`.
See more: Schwede, Global homotopy theory, Construction 3.5.6.
Catalogue: ht-con-skeletal-filtration-of-a-spectrum. -/
noncomputable def skeletonInclusion (X : OrthogonalSpectrum.{u}) :
    (skeleton m).obj X ⟶ (skeleton (m + 1)).obj X :=
  let t := (truncHoms (m + 1) X).coreprx
  (truncHoms m X).corepresentableBy.homEquiv.symm ⟨fun k hk => t.f k (by omega),
    fun k _ => t.continuous_f k _, fun k _ => t.f_base k _, fun k _ => t.f_act k _,
    fun n p k h _ => t.f_σ n p k h _⟩

/-- The `m`th latching space `L_m X = (sk_{m-1}X)(ℝᵐ)`, a based `O(m)`-space; `L₀X = ∗`.
See more: Schwede, Global homotopy theory, Construction 3.5.6.
Catalogue: ht-con-skeletal-filtration-of-a-spectrum. -/
noncomputable def latchingSpace (X : OrthogonalSpectrum.{u}) : Action TopCat.{u} O(m) :=
  (levelAction m).obj ((skeleton m).obj X)

/-- The `m`th latching map `ν_m = i_{m-1}(ℝᵐ) : L_m X → X(ℝᵐ)`, `O(m)`-equivariant.
See more: Schwede, Global homotopy theory, Construction 3.5.6.
Catalogue: ht-con-skeletal-filtration-of-a-spectrum. -/
noncomputable def latchingMap (X : OrthogonalSpectrum.{u}) :
    latchingSpace m X ⟶ (levelAction m).obj X :=
  (levelAction m).map ((skeletonι m).app X)

/-- The latching morphism `ν_m f = f(ℝᵐ) ∪ ν_m^Y : X(ℝᵐ) ∪_{L_m X} L_m Y → Y(ℝᵐ)` of `f : X → Y`.
See more: Schwede, Global homotopy theory, p. 386, prose before Definition 4.3.2.
Catalogue: ht-con-latching-morphism-of-a-map-of-orthogonal-spectra. -/
noncomputable def latchingMorphism {X Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y) :
    pushout (latchingMap m X) ((levelAction m).map ((skeleton m).map f)) ⟶ (levelAction m).obj Y :=
  pushout.desc ((levelAction m).map f) (latchingMap m Y)
    (((levelAction m).map_comp ((skeletonι m).app X) f).symm.trans
      ((congrArg (levelAction m).map ((skeletonι m).naturality f).symm).trans
        ((levelAction m).map_comp ((skeleton m).map f) ((skeletonι m).app Y))))

/-- A morphism `f : X → Y` of orthogonal spectra is a flat cofibration if, for every `m`, the
latching morphism `ν_m f : X(ℝᵐ) ∪_{L_m X} L_m Y → Y(ℝᵐ)` is an `O(m)`-cofibration.
See more: Schwede, Global homotopy theory, Definition 4.3.2.
Catalogue: ht-def-flat-cofibration-2. -/
def IsFlatCofibration {X Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y) : Prop :=
  ∀ m, Action.closedCellCofibrations O(m) (latchingMorphism m f)

/-- An orthogonal spectrum `Y` is flat if every latching map `ν_m : L_m Y → Y(ℝᵐ)` is an
`O(m)`-cofibration.
See more: Schwede, Global homotopy theory, Definition 4.3.2.
Catalogue: ht-def-flat-spectrum. -/
def IsFlat (Y : OrthogonalSpectrum.{u}) : Prop :=
  ∀ m, Action.closedCellCofibrations O(m) (latchingMap m Y)

/-- An orthogonal `G`-spectrum `X` is `G`-flat if every latching map `ν_m : L_m X → X(ℝᵐ)` is a
`(G × O(m))`-cofibration (`G` acting on `sk_{m-1}X` by functoriality).
See more: Schwede, Global homotopy theory, Definition 3.5.7.
Catalogue: ht-def-g-flat-orthogonal-g-spectrum. -/
def IsGFlat {H : Type} [Group H] [TopologicalSpace H] [ContinuousMul H]
    (X : OrthogonalGSpectrum.{u} H) : Prop :=
  ∀ m, Action.closedCellCofibrations (H × O(m)) ((levelGAction m).map
    (⟨(skeletonι m).app X.obj.V, fun g => (skeletonι m).naturality (X.obj.ρ g)⟩ :
      ((skeleton m).mapAction H).obj X.obj ⟶ X.obj))

end OrthogonalSpectrum
