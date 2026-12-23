import Canon.AlgebraicTopology.ModelCategory.Transferred
import Canon.AlgebraicTopology.ModelCategory.TopCat
import Canon.Topology.Category.CompactlyGenerated.Pointed
import Canon.AlgebraicTopology.Spectrum.Sequential
import Canon.AlgebraicTopology.Spectrum.Symmetric.Basic
import Canon.AlgebraicTopology.Spectrum.Symmetric.Simplicial
import Canon.AlgebraicTopology.Spectrum.Symmetric.Shift
import Canon.AlgebraicTopology.Spectrum.Symmetric.Injective
import Canon.AlgebraicTopology.Spectrum.Symmetric.StableModel
import Canon.AlgebraicTopology.Spectrum.Symmetric.Module
import Canon.AlgebraicTopology.Spectrum.Symmetric.DerivedCategory
import Canon.AlgebraicTopology.Spectrum.Symmetric.Detection
import Canon.AlgebraicTopology.Spectrum.Orthogonal.Basic
import Canon.AlgebraicTopology.ModelCategory.Equivariant.ModelStructure
import Canon.AlgebraicTopology.Spectrum.OmegaSpectrum

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial HomotopicalAlgebra

universe u w

namespace PointedCGWHTop

open TopCat.modelCategoryQuillen in
/-- A `Σn`-cofibration: an equivariant map of pointed `Σn`-spaces with the left lifting property
against every equivariant map whose underlying map is a Quillen fibration and weak equivalence.
The weak equivalences and fibrations tested are those of the underlying pointed spaces
(weak homotopy equivalences of the Delta-ifications; maps `f` with `Sing f` a Kan fibration), not
fixed-point-wise ones: these are the free, not the genuine, `Σn`-cofibrations.
Printed by the source (p. 69), not proved here: that an equivariant relative CW complex with `Σn`
acting cellularly, freely on the cells not in `X`, is a `Σn`-cofibration.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 69, unnumbered.
Catalogue: ht-def-n-cofibration. -/
def sigmaCofibrations (n : ℕ) :
    MorphismProperty (Action PointedCGWHTop.{u, w} (Equiv.Perm (Fin n))) :=
  Action.freeCofibrations PointedCGWHTop.{u, w} (Equiv.Perm (Fin n))

end PointedCGWHTop

namespace SymmetricSpectrum

/-- The singular functor `Sing : Sp^Σ_{T*} → Sp^Σ`, `(Sing X)ₙ = Sing Xₙ`, on maps
`(Sing f)ₙ = Sing fₙ`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 6.3.2.
Catalogue: ht-def-stable-equivalence-stable-fibration-stable-cofibration-for-t. -/
noncomputable def singFunctor : SymmetricSpectrum.{u} ⥤ SSet.SymmetricSpectrum.{u} where
  obj := sing
  map {X Y} f :=
    { app := fun n => TopCat.toSSet.map (TopCat.ofHom (Hom.app f n))
      base := fun n => by
        ext k x
        apply (TopCat.toSSetObjEquiv _ k).injective
        ext p
        exact f.base n
      act := fun n γ => by
        ext k x
        apply (TopCat.toSSetObjEquiv _ k).injective
        ext p
        exact f.act n γ _
      σ := fun n => by
        ext k ⟨x, t⟩
        apply (TopCat.toSSetObjEquiv _ k).injective
        ext p
        exact f.σ n _ _ }
  map_id X := SSet.SymmetricSpectrum.Hom.ext (funext fun n => TopCat.toSSet.map_id _)
  map_comp f g := SSet.SymmetricSpectrum.Hom.ext (funext fun n => TopCat.toSSet.map_comp _ _)

end SymmetricSpectrum

namespace SSet.SymmetricSpectrum

open SSet.modelCategoryQuillen in
/-- A map of simplicial symmetric spectra is a stable cofibration if it has the left lifting
property against every level trivial fibration (every `fₙ` a Kan fibration and a weak
equivalence).
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.4.1.
Catalogue: ht-def-cofibration-in-the-stable-model-structure-on-symmetric-spect. -/
def stableCofibrations : MorphismProperty SSet.SymmetricSpectrum.{u} :=
  MorphismProperty.llp fun _ _ f =>
    ∀ n, Fibration (Hom.app f n) ∧ IsWeakEquivalence (Hom.app f n)

/-- A map of simplicial symmetric spectra is a stable fibration if it has the right lifting
property against every stable trivial cofibration (a stable cofibration that is a stable
equivalence).
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.4.3.
Catalogue: ht-def-fibration-in-the-stable-model-structure-on-symmetric-spectra. -/
def stableFibrations : MorphismProperty SSet.SymmetricSpectrum.{u} :=
  (stableCofibrations ⊓ fun _ _ f => IsStableEquivalence f).rlp

end SSet.SymmetricSpectrum

namespace SymmetricSpectrum

/-- A map `f` of topological symmetric spectra is a stable equivalence if `Sing f` is a stable
equivalence of simplicial symmetric spectra.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 6.3.2.
Catalogue: ht-def-stable-equivalence-stable-fibration-stable-cofibration-for-t. -/
def stableEquivalences : MorphismProperty SymmetricSpectrum.{u} := fun _ _ f =>
  SSet.SymmetricSpectrum.IsStableEquivalence (singFunctor.map f)

/-- A map `f` of topological symmetric spectra is a stable fibration if `Sing f` is a stable
fibration of simplicial symmetric spectra.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 6.3.2.
Catalogue: ht-def-stable-equivalence-stable-fibration-stable-cofibration-for-t. -/
def stableFibrations : MorphismProperty SymmetricSpectrum.{u} :=
  SSet.SymmetricSpectrum.stableFibrations.inverseImage singFunctor

/-- Stable cofibrations of topological symmetric spectra: the maps with the left lifting property
against every stable trivial fibration (a map that is a stable fibration and a stable
equivalence).
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 6.3.2.
Catalogue: ht-def-stable-equivalence-stable-fibration-stable-cofibration-for-t. -/
def stableCofibrations : MorphismProperty SymmetricSpectrum.{u} :=
  (stableFibrations ⊓ stableEquivalences).llp

/-- `A` is stably cofibrant (cofibrant in the projective level and stable structures): `∗ → A`
is a stable cofibration, i.e. every map into the target of a stable trivial fibration lifts
along it.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 6.3.2.
Catalogue: ht-def-stable-equivalence-stable-fibration-stable-cofibration-for-t. -/
def IsStablyCofibrant (A : SymmetricSpectrum.{u}) : Prop :=
  ∀ ⦃E B : SymmetricSpectrum.{u}⦄ (p : E ⟶ B),
    (stableFibrations ⊓ stableEquivalences) p → ∀ g : A ⟶ B, ∃ h : A ⟶ E, h ≫ p = g

/-- The mapping space `Map(A, X)`, topologised as a subspace of `∏ₙ C(Aₙ, Xₙ)`.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 73, prose (remark, end of §6.3).
Catalogue: ht-def-candidate-stable-equivalence-for-topological-symmetric-spect. -/
def MapSpace (A X : SymmetricSpectrum.{u}) : Type u := A ⟶ X

/-- The topology of `Map(A, X)`, induced by `f ↦ (fₙ)ₙ`.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 73, prose (remark, end of §6.3).
Catalogue: ht-def-candidate-stable-equivalence-for-topological-symmetric-spect. -/
instance (A X : SymmetricSpectrum.{u}) : TopologicalSpace (MapSpace A X) :=
  .induced (fun f : A ⟶ X => fun n => Hom.app f n) inferInstance

/-- Precomposition `Map(f, X) : Map(B, X) → Map(A, X)`, `g ↦ g ∘ f`.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 73, prose (remark, end of §6.3).
Catalogue: ht-def-candidate-stable-equivalence-for-topological-symmetric-spect. -/
def MapSpace.precomp {A B : SymmetricSpectrum.{u}} (f : A ⟶ B) (X : SymmetricSpectrum.{u}) :
    C(MapSpace B X, MapSpace A X) where
  toFun g := f ≫ g
  continuous_toFun := continuous_induced_rng.2 (continuous_pi fun n =>
    (ContinuousMap.continuous_precomp (Hom.app f n)).comp
      ((continuous_apply n).comp continuous_induced_dom))

/-- The (not adopted) candidate stable equivalence: `f : A → B` has a cofibrant approximation
`f' : A' → B'` (`A'`, `B'` stably cofibrant, level equivalences `A' → A`, `B' → B`, commuting)
with `Map(f', X)` a weak homotopy equivalence for every Ω-spectrum `X` (every adjoint structure
map `Xₙ → ΩXₙ₊₁` a weak homotopy equivalence).
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 73, prose (remark, end of §6.3).
Catalogue: ht-def-candidate-stable-equivalence-for-topological-symmetric-spect. -/
def IsCandidateStableEquivalence {A B : SymmetricSpectrum.{u}} (f : A ⟶ B) : Prop :=
  ∃ (A' B' : SymmetricSpectrum.{u}) (f' : A' ⟶ B') (a : A' ⟶ A) (b : B' ⟶ B),
    IsStablyCofibrant A' ∧ IsStablyCofibrant B' ∧ levelEquivalences a ∧
      levelEquivalences b ∧ f' ≫ b = a ≫ f ∧ ∀ X : SymmetricSpectrum.{u},
        IsOmegaSpectrum X → (MapSpace.precomp f' X).IsWeakHomotopyEquiv

end SymmetricSpectrum

namespace SSet.SymmetricRingSpectrum

/-- A right `R`-module (Schwede's Definition 1.5, simplicial): pointed `Mₙ`, based
`Σn`-actions, equivariant `αₙ,ₘ : Mₙ ∧ Rₘ → Mₙ₊ₘ` (`k = n + m`), associative,
unital.
See more: Schwede, Symmetric spectra, Exercise E.IV.14.
Catalogue: ht-def-strongly-injective-module-over-a-symmetric-ring-spectrum. -/
structure RightModule (R : SSet.SymmetricRingSpectrum.{u}) where
  M : ℕ → SSet.{u}
  base : ∀ n, 𝟙_ SSet.{u} ⟶ M n
  act : ∀ n, Equiv.Perm (Fin n) →* Aut (M n)
  act_base : ∀ n γ, base n ≫ (act n γ).hom = base n
  action : ∀ n m k, n + m = k → (M n ⊗ R.R m ⟶ M k)
  action_base_left : ∀ n m k h, (base n ▷ R.R m) ≫ action n m k h = toUnit _ ≫ base k
  action_base_right : ∀ n m k h, (M n ◁ R.base m) ≫ action n m k h = toUnit _ ≫ base k
  action_equivariant : ∀ n m k (h : n + m = k) γ τ,
    ((act n γ).hom ⊗ₘ (R.act m τ).hom) ≫ action n m k h =
      action n m k h ≫ (act k ((finCongr h).permCongr (Equiv.Perm.blockSum n m (γ, τ)))).hom
  action_assoc : ∀ n m p,
    (action n m (n + m) rfl ▷ R.R p) ≫ action (n + m) p (n + m + p) rfl =
      (α_ _ _ _).hom ≫ (M n ◁ R.μ m p (m + p) rfl) ≫
        action n (m + p) (n + m + p) (Nat.add_assoc n m p).symm
  action_unit : ∀ n, (M n ◁ R.ι₀) ≫ action n 0 n rfl = (ρ_ (M n)).hom

/-- A homomorphism of right `R`-modules: based equivariant `fₙ` with
`fₙ₊ₘ ∘ αₙ,ₘ = αₙ,ₘ ∘ (fₙ ∧ Rₘ)`.
See more: Schwede, Symmetric spectra, Exercise E.IV.14.
Catalogue: ht-def-strongly-injective-module-over-a-symmetric-ring-spectrum. -/
@[ext]
structure RightModule.Hom {R : SSet.SymmetricRingSpectrum.{u}} (M N : R.RightModule) where
  app : ∀ n, M.M n ⟶ N.M n
  base : ∀ n, M.base n ≫ app n = N.base n
  act : ∀ n γ, (M.act n γ).hom ≫ app n = app n ≫ (N.act n γ).hom
  action : ∀ n m k h, M.action n m k h ≫ app k = (app n ▷ R.R m) ≫ N.action n m k h

/-- The category `mod-R` of right `R`-modules, with levelwise identities and composition
(notation plumbing: only the `Hom` structure above carries content).
See more: Schwede, Symmetric spectra, Exercise E.IV.14.
Catalogue: ht-def-strongly-injective-module-over-a-symmetric-ring-spectrum. -/
instance (R : SSet.SymmetricRingSpectrum.{u}) : Category R.RightModule where
  Hom := RightModule.Hom
  id M :=
    { app := fun _ => 𝟙 _
      base := fun _ => Category.comp_id _
      act := fun _ _ => by rw [Category.comp_id, Category.id_comp]
      action := fun _ _ _ _ => by rw [Category.comp_id, id_whiskerRight, Category.id_comp] }
  comp f g :=
    { app := fun n => f.app n ≫ g.app n
      base := fun n => by rw [← Category.assoc, f.base, g.base]
      act := fun n γ => by rw [← Category.assoc, f.act, Category.assoc, g.act, Category.assoc]
      action := fun n m k h => by
        rw [← Category.assoc, f.action, Category.assoc, g.action, ← Category.assoc,
          comp_whiskerRight] }
  id_comp _ := RightModule.Hom.ext (funext fun _ => Category.id_comp _)
  comp_id _ := RightModule.Hom.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := RightModule.Hom.ext (funext fun _ => Category.assoc _ _ _)

/-- The higher unit `ιₘ : Sᵐ → Rₘ` on `k`-simplices, `ι₀` at `m = 0` and
`ιₘ₊₁(v₁, …, vₘ₊₁) = μₘ,₁(ιₘ(v₁, …, vₘ), ι₁(vₘ₊₁))`.
See more: Schwede, Symmetric spectra, Remark 1.6(iii).
Catalogue: ht-def-strongly-injective-module-over-a-symmetric-ring-spectrum. -/
def higherUnit (R : SSet.SymmetricRingSpectrum.{u}) (k : SimplexCategoryᵒᵖ) :
    ∀ m, (Fin m → (Δ[1] : SSet.{u}).obj k) → (R.R m).obj k := fun m v => match m, v with
  | 0, _ => R.ι₀.app k PUnit.unit
  | m + 1, v => (R.μ m 1 (m + 1) rfl).app k
      ⟨higherUnit R k m (Fin.init v), R.ι₁.app k (v (Fin.last m))⟩

/-- The underlying symmetric spectrum of a right `R`-module `M`: the `Mₙ` with their
`Σn`-actions and `σₙ = αₙ,₁ ∘ (Mₙ ∧ ι₁)`. By associativity `σᵐ = αₙ,ₘ ∘ (Mₙ ∧ ιₘ)`, which is
`Σn × Σm`-equivariant because `α` is and `ιₘ` is `Σm`-equivariant (generalized centrality,
proved in the `equivariant` field from `μ_central`, `μ_equivariant` and `μ_assoc`, since `Σm` is
generated by the transpositions of adjacent letters).
See more: Schwede, Symmetric spectra, Remark 1.6(iii).
Catalogue: ht-def-strongly-injective-module-over-a-symmetric-ring-spectrum. -/
def RightModule.toSymmetricSpectrum {R : SSet.SymmetricRingSpectrum.{u}} (M : R.RightModule) :
    SSet.SymmetricSpectrum.{u} where
  X := M.M
  base := M.base
  act := M.act
  act_base := M.act_base
  σ n := (M.M n ◁ R.ι₁) ≫ M.action n 1 (n + 1) rfl
  σ_base n := by
    rw [← Category.assoc, ← whisker_exchange, Category.assoc, M.action_base_left,
      ← Category.assoc, comp_toUnit]
  σ_boundary n := by
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, R.ι₁_boundary,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, M.action_base_right, ← Category.assoc,
      comp_toUnit]
  equivariant n m γ τ k x v := by
    have key : ∀ m x v, SSet.SymmetricSpectrum.iterStructureMap
        (fun n => (M.M n ◁ R.ι₁) ≫ M.action n 1 (n + 1) rfl) n k m x v =
          (M.action n m (n + m) rfl).app k ⟨x, R.higherUnit k m v⟩ := by
      intro m
      induction m with
      | zero => exact fun x _ =>
          (ConcreteCategory.congr_hom (NatTrans.congr_app (M.action_unit n) k) ⟨x, ⟨⟩⟩).symm
      | succ m ih =>
        intro x v
        exact (congrArg (fun y => (M.action (n + m) 1 (n + m + 1) rfl).app k
          ⟨y, R.ι₁.app k (v (Fin.last m))⟩) (ih x (Fin.init v))).trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (M.action_assoc n m 1) k)
              ⟨⟨x, R.higherUnit k m (Fin.init v)⟩, R.ι₁.app k (v (Fin.last m))⟩)
    have μeq : ∀ a b c (h : a + b = c) γ τ x y,
        (R.μ a b c h).app k ⟨(R.act a γ).hom.app k x, (R.act b τ).hom.app k y⟩ =
          (R.act c ((finCongr h).permCongr (Equiv.Perm.blockSum a b (γ, τ)))).hom.app k
            ((R.μ a b c h).app k ⟨x, y⟩) := fun a b c h γ τ x y =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (R.μ_equivariant a b c h γ τ) k) ⟨x, y⟩
    have hι : ∀ m (τ : Equiv.Perm (Fin m)) (v : Fin m → (Δ[1] : SSet.{u}).obj k),
        R.higherUnit k m (fun i => v (τ.symm i)) =
          (R.act m τ).hom.app k (R.higherUnit k m v) := by
      have hL (a b : ℕ) (γ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) (j : Fin a) :
          (Equiv.Perm.blockSum a b (γ, τ)).symm (Fin.castAdd b j) =
            Fin.castAdd b (γ.symm j) := by
        rw [Equiv.symm_apply_eq]
        simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
          MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
          Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
          Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
      have hR (a b : ℕ) (γ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) (j : Fin b) :
          (Equiv.Perm.blockSum a b (γ, τ)).symm (Fin.natAdd a j) = Fin.natAdd a (τ.symm j) := by
        rw [Equiv.symm_apply_eq]
        simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
          MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
          Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
          Equiv.sumCongr_apply, Sum.map_inr, Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
      have act_one (a : ℕ) (y : (R.R a).obj k) : (R.act a 1).hom.app k y = y := by
        rw [map_one]; rfl
      have cong (a : ℕ) (ρ : Equiv.Perm (Fin a)) (y : (R.R a).obj k) :
          (R.act a ((finCongr rfl).permCongr ρ)).hom.app k y = (R.act a ρ).hom.app k y :=
        congrArg (fun ρ => (R.act a ρ).hom.app k y) (Equiv.ext fun _ => rfl)
      have mono (m : ℕ) (s : Set (Equiv.Perm (Fin m)))
          (hs : ∀ τ ∈ s, ∀ v : Fin m → (Δ[1] : SSet.{u}).obj k,
            R.higherUnit k m (fun i => v (τ.symm i)) =
              (R.act m τ).hom.app k (R.higherUnit k m v))
          (htop : Submonoid.closure s = ⊤) (τ : Equiv.Perm (Fin m))
          (v : Fin m → (Δ[1] : SSet.{u}).obj k) :
          R.higherUnit k m (fun i => v (τ.symm i)) =
            (R.act m τ).hom.app k (R.higherUnit k m v) := by
        have hτ : τ ∈ Submonoid.closure s := htop ▸ Submonoid.mem_top τ
        induction hτ using Submonoid.closure_induction generalizing v with
        | mem τ h => exact hs τ h v
        | one => rw [map_one]; rfl
        | mul τ τ' _ _ h h' =>
          rw [map_mul, Aut.Aut_mul_def]
          exact (h fun i => v (τ'.symm i)).trans (congrArg _ (h' v))
      intro m
      induction m with
      | zero => intro τ v; rw [Subsingleton.elim τ 1, map_one]; rfl
      | succ m ih =>
        have hblock (γ : Equiv.Perm (Fin m)) (v : Fin (m + 1) → (Δ[1] : SSet.{u}).obj k) :
            R.higherUnit k (m + 1) (fun i => v ((Equiv.Perm.blockSum m 1 (γ, 1)).symm i)) =
              (R.act (m + 1) (Equiv.Perm.blockSum m 1 (γ, 1))).hom.app k
                (R.higherUnit k (m + 1) v) := by
          have h1 : (Fin.init fun i => v ((Equiv.Perm.blockSum m 1 (γ, 1)).symm i)) =
              fun i => Fin.init v (γ.symm i) := funext fun i => congrArg v (hL m 1 γ 1 i)
          have h2 : v ((Equiv.Perm.blockSum m 1 (γ, 1)).symm (Fin.last m)) = v (Fin.last m) :=
            congrArg v (hR m 1 γ 1 0)
          show (R.μ m 1 (m + 1) rfl).app k ⟨R.higherUnit k m
              (Fin.init fun i => v ((Equiv.Perm.blockSum m 1 (γ, 1)).symm i)),
              R.ι₁.app k (v ((Equiv.Perm.blockSum m 1 (γ, 1)).symm (Fin.last m)))⟩ = _
          rw [h1, h2, ih γ (Fin.init v), ← act_one 1 (R.ι₁.app k _), μeq]
          exact cong _ _ _
        refine mono (m + 1) _ ?_ (Equiv.Perm.mclosure_swap_castSucc_succ m)
        rintro _ ⟨i, rfl⟩ v
        cases m with
        | zero => exact i.elim0
        | succ k' =>
          induction i using Fin.lastCases with
          | cast j =>
            have hs : Equiv.swap (Fin.castSucc (Fin.castSucc j)) (Fin.succ (Fin.castSucc j)) =
                Equiv.Perm.blockSum (k' + 1) 1 (Equiv.swap j.castSucc j.succ, 1) := by
              refine Equiv.symm_bijective.injective (Equiv.ext fun x => ?_)
              rw [Equiv.symm_swap]
              induction x using Fin.lastCases with
              | last =>
                exact (Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last _).ne'
                  (Fin.succ_castSucc j ▸ (Fin.castSucc_lt_last _).ne')).trans
                    (hR (k' + 1) 1 _ 1 0).symm
              | cast y =>
                refine ((congrArg (fun z => Equiv.swap _ z y.castSucc)
                  (Fin.succ_castSucc j)).trans
                  ((Fin.castSucc_injective _).swap_apply _ _ _)).trans ?_
                exact (congrArg Fin.castSucc (congrArg (· y) (Equiv.symm_swap _ _).symm)).trans
                  (hL (k' + 1) 1 _ 1 y).symm
            beta_reduce; rw [hs]; exact hblock _ v
          | last =>
            beta_reduce
            have val (a b : ℕ) (β : Equiv.Perm (Fin b)) (i : Fin (a + b)) :
                (Equiv.Perm.blockSum a b (1, β) i : ℕ) =
                  if h : (i : ℕ) < a then (i : ℕ) else
                    a + β ⟨i - a, by have := i.isLt; omega⟩ := by
              refine Fin.addCases (fun j => ?_) (fun j => ?_) i
              · simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
                  MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
                  Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply,
                  finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Equiv.Perm.coe_one,
                  Sum.map_inl, id_eq, finSumFinEquiv_apply_left, Fin.val_castAdd, j.isLt, dif_pos]
              · simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
                  MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
                  Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply,
                  finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
                  finSumFinEquiv_apply_right, Fin.val_natAdd, Nat.add_sub_cancel_left, Fin.eta]
                rw [dif_neg (by omega)]
            have hperm : (finCongr (Nat.add_assoc k' 1 1).symm).permCongr
                (Equiv.Perm.blockSum k' (1 + 1) (1, Equiv.Perm.blockShuffle 1 1)) =
                  Equiv.swap (Fin.last k').castSucc (Fin.last k').succ := by
              have h0 : Equiv.Perm.blockShuffle 1 1 0 = 1 := by decide
              have h1 : Equiv.Perm.blockShuffle 1 1 1 = 0 := by decide
              refine Equiv.ext fun ⟨x, hx⟩ => Fin.ext ?_
              simp only [Equiv.permCongr_apply, finCongr_apply, finCongr_symm, Fin.val_cast, val,
                Equiv.swap_apply_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_last, Fin.val_succ]
              obtain hx' | hx' | hx' : x < k' ∨ x = k' ∨ x = k' + 1 := by omega
              · rw [dif_pos hx', if_neg (by omega), if_neg (by omega)]
              · subst x
                rw [dif_neg (by omega), if_pos rfl]
                simp only [Nat.sub_self]
                exact congrArg (k' + ·) (congrArg Fin.val h0)
              · subst x
                rw [dif_neg (by omega), if_neg (by omega), if_pos rfl]
                simp only [Nat.add_sub_cancel_left]
                exact congrArg (k' + ·) (congrArg Fin.val h1)
            have dec (w : Fin (k' + 1 + 1) → (Δ[1] : SSet.{u}).obj k) :
                R.higherUnit k (k' + 1 + 1) w =
                  (R.μ k' (1 + 1) (k' + 1 + 1) (Nat.add_assoc k' 1 1).symm).app k
                    ⟨R.higherUnit k k' (Fin.init (Fin.init w)),
                      (R.μ 1 1 (1 + 1) rfl).app k
                        ⟨R.ι₁.app k (w (Fin.last k').castSucc),
                          R.ι₁.app k (w (Fin.last (k' + 1)))⟩⟩ :=
              ConcreteCategory.congr_hom (NatTrans.congr_app (R.μ_assoc k' 1 1) k)
                ⟨⟨_, _⟩, _⟩
            have central (x : (R.R 1).obj k) (t : (Δ[1] : SSet.{u}).obj k) :
                (R.act (1 + 1) (Equiv.Perm.blockShuffle 1 1)).hom.app k
                  ((R.μ 1 1 (1 + 1) rfl).app k ⟨x, R.ι₁.app k t⟩) =
                    (R.μ 1 1 (1 + 1) rfl).app k ⟨R.ι₁.app k t, x⟩ :=
              ConcreteCategory.congr_hom (NatTrans.congr_app (R.μ_central 1) k) ⟨x, t⟩
            have e1 : Fin.init (Fin.init fun i =>
                v ((Equiv.swap (Fin.last k').castSucc (Fin.last k').succ).symm i)) =
                  Fin.init (Fin.init v) := funext fun i => congrArg v (by
              rw [Equiv.symm_swap]
              exact Equiv.swap_apply_of_ne_of_ne
                (fun h => (Fin.castSucc_lt_last i).ne (Fin.castSucc_injective _ h))
                (Fin.castSucc_lt_last _).ne)
            have e2 : v ((Equiv.swap (Fin.last k').castSucc (Fin.last k').succ).symm
                (Fin.last k').castSucc) = v (Fin.last (k' + 1)) := by
              rw [Equiv.symm_swap, Equiv.swap_apply_left]; rfl
            have e3 : v ((Equiv.swap (Fin.last k').castSucc (Fin.last k').succ).symm
                (Fin.last (k' + 1))) = v (Fin.last k').castSucc := by
              rw [Equiv.symm_swap]; exact congrArg v (Equiv.swap_apply_right _ _)
            rw [dec, dec, e1, e2, e3, ← central, ← act_one k' (R.higherUnit k k' _), μeq,
              hperm, act_one]
    refine (key m _ _).trans (Eq.trans ?_ (congrArg _ (key m x v).symm))
    rw [hι]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (M.action_equivariant n m (n + m) rfl γ τ) k) ⟨x, R.higherUnit k m v⟩).trans
        (congrArg (fun ρ => (M.act (n + m) ρ).hom.app k _) (Equiv.ext fun _ => rfl))

/-- A right `R`-module `M` is strongly injective if every homomorphism `g : A → M` extends along
every homomorphism `i : A → B` of `R`-modules that is levelwise injective and levelwise a weak
equivalence of simplicial sets.
See more: Schwede, Symmetric spectra, Exercise E.IV.14.
Catalogue: ht-def-strongly-injective-module-over-a-symmetric-ring-spectrum. -/
def RightModule.IsStronglyInjective {R : SSet.SymmetricRingSpectrum} (M : R.RightModule) :
    Prop :=
  ∀ ⦃A B : R.RightModule⦄ (i : RightModule.Hom A B), (∀ n, Mono (i.app n)) →
    (∀ n, IsWeakEquivalence (i.app n)) → ∀ g : RightModule.Hom A M,
      ∃ h : RightModule.Hom B M, ∀ n, i.app n ≫ h.app n = g.app n

end SSet.SymmetricRingSpectrum
