import Canon.AlgebraicTopology.Spectrum.SModule.Basic
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

universe u v

open CategoryTheory Limits Opposite Module

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

section SModule

variable {𝕃 : Monad (Spectrum.{u, v} 𝕌)} (L : LSmashStructure 𝕃)

/-- The unit map `λ : S ∧_𝕃 M → M` of an S-module is an isomorphism. -/
theorem LSmashStructure.SModule.isIso_unitMap (M : L.SModule) : IsIso (L.unitMap.app M.obj) :=
  M.property

/-- Maps of `𝕃`-spectra `S^q_S → M` correspond to maps of spectra `S^q → F_𝕃(S, M)`
(`S ∧_𝕃 𝕃S^q ≅ 𝕃S^q ∧_𝕃 S`, then `− ∧_𝕃 S ⊣ F_𝕃(S, −)` and `𝕃 ⊣ forget`). -/
theorem LSmashStructure.sphereSModule_homEquiv (q : ℕ)
    (E : SuspensionSpectrum.{u, 0, v} 𝕌 (OnePoint.infty : OnePoint (EuclideanSpace ℝ (Fin q))))
    (M : 𝕃.Algebra) :
    Nonempty ((L.sphereSModule q E ⟶ M) ≃
      (E.spectrum ⟶ ((L.function.obj (op L.sphere)).obj M).A)) :=
  ⟨((L.braid L.sphere (𝕃.free.obj E.spectrum)).homCongr (Iso.refl M)).trans
    (((L.adj L.sphere).homEquiv _ M).trans (𝕃.adj.homEquiv _ _))⟩

/-- Maps of `𝕃`-spectra `S^{-V}_S → M` correspond to maps of spectra `S^{-V} → F_𝕃(S, M)`. -/
theorem LSmashStructure.negSphereSModule_homEquiv (V : 𝕌) (E : SphereSpectrum.{u, v} V)
    (M : 𝕃.Algebra) :
    Nonempty ((L.negSphereSModule V E ⟶ M) ≃
      (E.spectrum ⟶ ((L.function.obj (op L.sphere)).obj M).A)) :=
  ⟨((L.braid L.sphere (𝕃.free.obj E.spectrum)).homCongr (Iso.refl M)).trans
    (((L.adj L.sphere).homEquiv _ M).trans (𝕃.adj.homEquiv _ _))⟩

/-- Once `λ_S : S ∧_𝕃 S → S` is invertible, `S ∧_𝕃 N` is an S-module for every `𝕃`-spectrum `N`,
by the recorded law `λ_{S ∧ N} ∘ α_{S,S,N} = λ_S ∧ 1_N`. -/
theorem LSmashStructure.isSModule_smash_sphere (hS : L.IsSModule L.sphere) (N : 𝕃.Algebra) :
    L.IsSModule ((L.smash.obj L.sphere).obj N) := by
  have : IsIso (L.unitMap.app L.sphere) := hS
  have e : L.unitMap.app ((L.smash.obj L.sphere).obj N) =
      inv (L.assoc L.sphere L.sphere N).hom ≫ (L.smash.map (L.unitMap.app L.sphere)).app N := by
    rw [← L.unitMap_assoc L.sphere N, IsIso.inv_hom_id_assoc]
  show IsIso _
  rw [e]
  infer_instance

/-- `S ∧_𝕃 𝕃X` is an S-module once `λ_S` is invertible. -/
theorem LSmashStructure.isSModule_freeSModule (hS : L.IsSModule L.sphere)
    (X : Spectrum.{u, v} 𝕌) : L.IsSModule (L.freeSModule X) :=
  L.isSModule_smash_sphere hS _

/-- The sphere S-module `S^q_S` is an S-module once `λ_S` is invertible. -/
theorem LSmashStructure.isSModule_sphereSModule (hS : L.IsSModule L.sphere) (q : ℕ)
    (E : SuspensionSpectrum.{u, 0, v} 𝕌 (OnePoint.infty : OnePoint (EuclideanSpace ℝ (Fin q)))) :
    L.IsSModule (L.sphereSModule q E) :=
  L.isSModule_smash_sphere hS _

/-- The sphere S-module `S^{-V}_S` is an S-module once `λ_S` is invertible. -/
theorem LSmashStructure.isSModule_negSphereSModule (hS : L.IsSModule L.sphere) (V : 𝕌)
    (E : SphereSpectrum.{u, v} V) : L.IsSModule (L.negSphereSModule V E) :=
  L.isSModule_smash_sphere hS _

/-- `S ∧_𝕃 𝕃X` as an object of `𝓜_S`, once `λ_S` is invertible. -/
def LSmashStructure.freeSModuleObj (hS : L.IsSModule L.sphere) (X : Spectrum.{u, v} 𝕌) :
    L.SModule :=
  ⟨L.freeSModule X, L.isSModule_freeSModule hS X⟩

/-- `S^q_S` as an object of `𝓜_S`, once `λ_S` is invertible. -/
def LSmashStructure.sphereSModuleObj (hS : L.IsSModule L.sphere) (q : ℕ)
    (E : SuspensionSpectrum.{u, 0, v} 𝕌 (OnePoint.infty : OnePoint (EuclideanSpace ℝ (Fin q)))) :
    L.SModule :=
  ⟨L.sphereSModule q E, L.isSModule_sphereSModule hS q E⟩

/-- `S^{-V}_S` as an object of `𝓜_S`, once `λ_S` is invertible. -/
def LSmashStructure.negSphereSModuleObj (hS : L.IsSModule L.sphere) (V : 𝕌)
    (E : SphereSpectrum.{u, v} V) : L.SModule :=
  ⟨L.negSphereSModule V E, L.isSModule_negSphereSModule hS V E⟩

/-- Every map of S-modules is homotopic to itself (the constant homotopy `h_t = f`). -/
theorem LSmashStructure.SModule.homotopyRel_refl {M N : L.SModule} (f : M ⟶ N) :
    SModule.homotopyRel L f f :=
  ⟨{ toTensorHom := ⟨fun V => (f.hom.f.hom.map V).comp ContinuousMap.snd,
        fun V _ => f.hom.f.hom.map_base V, fun V W h _ p => f.hom.f.hom.map_structureMap V W h p⟩
     slice_comm := fun _ => f.hom.h
     slice_zero := rfl
     slice_one := rfl }⟩

/-- A homotopy `f ≃ g` gives, at every level `V` and point `x ∈ M_V`, a path in `N_V` from
`f_V(x)` to `g_V(x)`. -/
theorem LSmashStructure.SModule.Homotopy.nonempty_path {M N : L.SModule} {f g : M ⟶ N}
    (H : SModule.Homotopy L f g) (V : 𝕌) (x : M.obj.A.obj.space V) :
    Nonempty (Path (f.hom.f.hom.map V x) (g.hom.f.hom.map V x)) :=
  ⟨{ toFun := fun t => H.toTensorHom.map V (t, x)
     continuous_toFun :=
       (H.toTensorHom.map V).continuous.comp (continuous_id.prodMk continuous_const)
     source' := congrArg (fun φ : M.obj.A.obj ⟶ N.obj.A.obj => φ.map V x) H.slice_zero
     target' := congrArg (fun φ : M.obj.A.obj ⟶ N.obj.A.obj => φ.map V x) H.slice_one }⟩

/-- Every stage `h_t` of a homotopy of maps of S-modules is a map of S-modules. -/
theorem LSmashStructure.SModule.Homotopy.exists_slice {M N : L.SModule} {f g : M ⟶ N}
    (H : SModule.Homotopy L f g) (t : unitInterval) :
    ∃ φ : M ⟶ N, φ.hom.f.hom = H.toTensorHom.slice t :=
  ⟨ObjectProperty.homMk ⟨ObjectProperty.homMk (H.toTensorHom.slice t), H.slice_comm t⟩, rfl⟩

/-- A morphism of S-modules is a weak equivalence if and only if its underlying map of
spectra is one. -/
theorem LSmashStructure.SModule.weakEquivalences_iff {M N : L.SModule} (f : M ⟶ N) :
    SModule.weakEquivalences L f ↔ Spectrum.IsWeakEquivalence f.hom.f :=
  Iff.rfl

/-- The identity of an S-module is a weak equivalence. -/
theorem LSmashStructure.SModule.weakEquivalences_id (M : L.SModule) :
    SModule.weakEquivalences L (𝟙 M) := by
  intro V k x
  refine ⟨fun a b hab => ?_, fun b => ⟨b, ?_⟩⟩
  · induction a using Quotient.inductionOn'
    induction b using Quotient.inductionOn'
    exact hab
  · induction b using Quotient.inductionOn'
    rfl

/-- Weak equivalences of S-modules are closed under composition. -/
theorem LSmashStructure.SModule.weakEquivalences_comp {M N P : L.SModule} {f : M ⟶ N}
    {g : N ⟶ P} (hf : SModule.weakEquivalences L f) (hg : SModule.weakEquivalences L g) :
    SModule.weakEquivalences L (f ≫ g) := by
  intro V k x
  have e : Prespectrum.Hom.mapHomotopyGroup (f ≫ g).hom.f.hom V (Fin k) x _ rfl =
      Prespectrum.Hom.mapHomotopyGroup g.hom.f.hom V (Fin k) _ _ rfl ∘
        Prespectrum.Hom.mapHomotopyGroup f.hom.f.hom V (Fin k) x _ rfl :=
    funext fun q => Quotient.inductionOn q fun _ => rfl
  exact e ▸ (hg V k _).comp (hf V k x)

/-- Every point of `PN_V` is a path starting at the basepoint of `N_V`. -/
theorem PathLSpectrum.pathEquiv_apply_zero {N : 𝕃.Algebra} (P : PathLSpectrum N) (V : 𝕌)
    (x : P.carrier.A.obj.space V) : (P.pathEquiv V x).1 0 = N.A.obj.base V :=
  (P.pathEquiv V x).2

/-- The `𝕃`-level fiber `F_f` is the pullback of `f : M → N` and the endpoint `PN → N`. -/
theorem PathLSpectrum.exists_isPullback_fiber [HasPullbacks 𝕃.Algebra] {M N : 𝕃.Algebra}
    (f : M ⟶ N) (P : PathLSpectrum N) :
    ∃ (p : P.fiber f ⟶ M) (q : P.fiber f ⟶ P.carrier), IsPullback p q f P.endpoint :=
  ⟨pullback.fst f P.endpoint, pullback.snd f P.endpoint, IsPullback.of_hasPullback _ _⟩

/-- The fiber `S ∧_𝕃 F_f` maps to the path S-module `S ∧_𝕃 PN` and to `S ∧_𝕃 M` over `S ∧_𝕃 N`. -/
theorem LSmashStructure.fiberSModule_square [HasPullbacks 𝕃.Algebra] {M N : L.SModule}
    (f : M ⟶ N) (P : PathLSpectrum N.obj) :
    ∃ (a : L.fiberSModule f P ⟶ L.pathSModule P)
      (b : L.fiberSModule f P ⟶ (L.smash.obj L.sphere).obj M.obj),
      a ≫ (L.smash.obj L.sphere).map P.endpoint = b ≫ (L.smash.obj L.sphere).map f.hom :=
  ⟨(L.smash.obj L.sphere).map (pullback.snd f.hom P.endpoint : P.fiber f.hom ⟶ P.carrier),
    (L.smash.obj L.sphere).map (pullback.fst f.hom P.endpoint : P.fiber f.hom ⟶ M.obj),
    ((Functor.map_comp _ _ _).symm.trans (congrArg _ pullback.condition.symm)).trans
      (Functor.map_comp _ _ _)⟩

/-- The evaluation `ev_0 : PN → N` is the trivial map: every path starts at the basepoint. -/
theorem PathLSpectrum.eval_zero_apply {N : 𝕃.Algebra} (P : PathLSpectrum N) (V : 𝕌)
    (x : P.carrier.A.obj.space V) : (P.eval 0).f.hom.map V x = N.A.obj.base V :=
  (P.eval_apply 0 V x).trans (P.pathEquiv V x).2

/-- The path S-module `S ∧_𝕃 PN` is an S-module once `λ_S` is invertible. -/
theorem LSmashStructure.isSModule_pathSModule (hS : L.IsSModule L.sphere) {N : 𝕃.Algebra}
    (P : PathLSpectrum N) : L.IsSModule (L.pathSModule P) :=
  L.isSModule_smash_sphere hS _

/-- The fiber `S ∧_𝕃 F_f` is an S-module once `λ_S` is invertible. -/
theorem LSmashStructure.isSModule_fiberSModule [HasPullbacks 𝕃.Algebra]
    (hS : L.IsSModule L.sphere) {M N : L.SModule} (f : M ⟶ N) (P : PathLSpectrum N.obj) :
    L.IsSModule (L.fiberSModule f P) :=
  L.isSModule_smash_sphere hS _

/-- The square of Remark II.1.5 with corners `S ∧_𝕃 F_f`, `S ∧_𝕃 PN`, `M` and `N` commutes:
`S ∧_𝕃 F_f → S ∧_𝕃 PN → N` (`S ∧_𝕃 ev_1`, then `λ_N`) equals `S ∧_𝕃 F_f → M → N`
(`S ∧_𝕃 pr_M`, then `λ_M`, then `f`). -/
theorem LSmashStructure.fiberSModule_square_unitMap [HasPullbacks 𝕃.Algebra] {M N : L.SModule}
    (f : M ⟶ N) (P : PathLSpectrum N.obj) :
    ((L.smash.obj L.sphere).map (pullback.snd f.hom P.endpoint) :
        L.fiberSModule f P ⟶ L.pathSModule P) ≫
      ((L.smash.obj L.sphere).map P.endpoint ≫ L.unitMap.app N.obj) =
    ((L.smash.obj L.sphere).map (pullback.fst f.hom P.endpoint) ≫ L.unitMap.app M.obj :
        L.fiberSModule f P ⟶ M.obj) ≫ f.hom := by
  have nat := L.unitMap.naturality f.hom
  rw [Functor.id_map] at nat
  have h : ∀ {X : 𝕃.Algebra} (p : X ⟶ M.obj) (q : X ⟶ P.carrier), p ≫ f.hom = q ≫ P.endpoint →
      (L.smash.obj L.sphere).map q ≫ (L.smash.obj L.sphere).map P.endpoint ≫
        L.unitMap.app N.obj = ((L.smash.obj L.sphere).map p ≫ L.unitMap.app M.obj) ≫ f.hom := by
    intro X p q hpq
    rw [Category.assoc, ← nat, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, hpq]
  exact h _ _ pullback.condition

/-- Homotopic maps of S-modules are equal in `h𝓜_S`. -/
theorem LSmashStructure.SModule.HomotopyCategory.map_eq {M N : L.SModule} {f g : M ⟶ N}
    (H : SModule.Homotopy L f g) :
    ((Quotient.functor (SModule.homotopyRel L) : _ ⥤ SModule.HomotopyCategory L)).map f =
      (Quotient.functor (SModule.homotopyRel L)).map g :=
  CategoryTheory.Quotient.sound _ ⟨H⟩

/-- `𝒟_S` is a localization of `h𝓜_S` at the (images of the) weak equivalences. -/
theorem LSmashStructure.SModule.DerivedCategory.exists_isLocalization :
    ∃ Q : SModule.HomotopyCategory L ⥤ SModule.DerivedCategory L,
      Q.IsLocalization ((SModule.weakEquivalences L).map (Quotient.functor _)) :=
  ⟨MorphismProperty.Q _, inferInstance⟩

/-- A weak equivalence of S-modules becomes an isomorphism in `𝒟_S`. -/
theorem LSmashStructure.SModule.DerivedCategory.isIso_map {M N : L.SModule} (f : M ⟶ N)
    (hf : SModule.weakEquivalences L f) :
    IsIso ((Quotient.functor (SModule.homotopyRel L) ⋙
      (MorphismProperty.Q _ : SModule.HomotopyCategory L ⥤ SModule.DerivedCategory L)).map f) :=
  MorphismProperty.Q_inverts _ _ (MorphismProperty.map_mem_map _ _ f hf)

end SModule

variable {A : IndexingSet U}

/-- `E^1 = π_{-1}(E)`: the cohomological index is the negative of the homotopy index. -/
theorem Spectrum.upperHomotopyGroup_one (E : Spectrum.{u, v} A) (V : A) (h h') :
    E.upperHomotopyGroup 1 V h = E.homotopyGroup (-1) V h' :=
  rfl

/-- `E^{-n} = E_n = πₙ(E)`. -/
theorem Spectrum.upperHomotopyGroup_neg (E : Spectrum.{u, v} A) (n : ℤ) (V : A) (h h') :
    E.upperHomotopyGroup (-n) V h = E.homotopyGroup n V h' := by
  unfold Spectrum.upperHomotopyGroup Spectrum.homotopyGroup
  rw [neg_neg]

/-- The spectrum with every level a point. -/
def trivialSpectrum (A : IndexingSet U) : Spectrum.{u, 0} A :=
  ⟨{ space := fun _ => PUnit
     base := fun _ => PUnit.unit
     structureMap := fun _ _ _ => ContinuousMap.const _ PUnit.unit
     structureMap_base := fun _ _ _ _ => rfl
     structureMap_infty := fun _ _ _ _ => rfl
     structureMap_self := fun _ _ => rfl
     structureMap_trans := fun _ _ _ _ _ _ _ _ => rfl }, by
    intro V W h
    have : Subsingleton (ContinuousMap.BasedMap (OnePoint.infty : OnePoint ↥(W.1 ⊓ V.1ᗮ))
        PUnit.unit) :=
      ⟨fun f g => Subtype.ext (ContinuousMap.ext fun _ => rfl)⟩
    exact ⟨continuous_of_const fun _ _ => Subsingleton.elim _ _,
      fun s _ => Subsingleton.set_cases (p := IsOpen) isOpen_empty isOpen_univ _,
      ⟨fun _ _ _ => rfl, fun y => ⟨PUnit.unit, Subsingleton.elim _ _⟩⟩⟩⟩

/-- Degenerate case: the trivial spectrum is coconnective. -/
theorem Spectrum.isCoconnective_trivialSpectrum : (trivialSpectrum A).IsCoconnective := by
  intro q _ V h
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn'
  induction b using Quotient.inductionOn'
  exact congrArg _ (Subtype.ext (ContinuousMap.ext fun _ => rfl))

/-- `E` is coconnective iff `π_k(E_V, *)` is trivial for every level `V` and every `k > dim V`. -/
theorem Spectrum.isCoconnective_iff (E : Spectrum.{u, v} A) :
    E.IsCoconnective ↔ ∀ (V : A) (k : ℕ), finrank ℝ V.1 < k →
      Subsingleton (HomotopyGroup (Fin k) (E.obj.space V) (E.obj.base V)) := by
  constructor
  · intro hE V k hk
    have := hE ((k : ℤ) - finrank ℝ V.1) (by omega) V (by omega)
    unfold Spectrum.homotopyGroup at this
    rwa [show ((k : ℤ) - finrank ℝ V.1 + finrank ℝ V.1).toNat = k by omega] at this
  · intro hE q hq V h
    unfold Spectrum.homotopyGroup
    exact hE V _ (by omega)

end CoordinateFree
