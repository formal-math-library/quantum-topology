import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Resolution
import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.Basic
import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.Pushforward
import Canon.Lemmas.ClassicalLanglands.CurveBridge.EvalTensor
import Canon.Lemmas.ClassicalLanglands.SquareRoot.FrameTensor

/-!
# Exactness of tensor products of modules with frames

Near a point where a module `N` has a frame `e`, a section of `M ⊗ N` is uniquely a sum
`∑ mⱼ ⊗ eⱼ`. So tensoring with `N` keeps short exact sequences of modules with frames short exact.

## Main results

* `AlgebraicGeometry.Scheme.Modules.shortExact_tensorObj`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace
open ClassicalLanglands.CurveBridge (IsFrame HasFrames frameMap)

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M M' N : X.Modules}

/-- Products of sections with a fixed section, as an additive map. -/
def tmulRight {U : X.Opens} (n : Γ(N, U)) : Γ(M, U) →+ Γ(tensorObj M N, U) :=
  AddMonoidHom.mk' (fun m => tmul m n) fun m m' => add_tmul_left m m' n

/-- Where `M` and `N` have frames, a section of `M ⊗ N` is uniquely a combination of the frame
of `N` with coefficients in `M`. -/
theorem bijective_sum_tmul {ι κ : Type*} [Fintype ι] [Fintype κ] {U : X.Opens}
    {f : ι → Γ(M, U)} {e : κ → Γ(N, U)} (hf : IsFrame M f) (he : IsFrame N e) {V : X.Opens}
    (h : V ≤ U) :
    Function.Bijective fun m : κ → Γ(M, V) => ∑ j, tmul (m j) (sectionRes N h (e j)) := by
  classical
  let c : (ι × κ → Γ(X, V)) → κ → Γ(M, V) :=
    fun a j => frameMap M f h fun i => a (i, j)
  have hc : Function.Bijective c := by
    refine ⟨fun a b hab => funext fun p => ?_, fun m => ?_⟩
    · exact congrFun ((hf V h).1 (congrFun hab p.2)) p.1
    · choose a ha using fun j => (hf V h).2 (m j)
      exact ⟨fun p => a p.2 p.1, funext ha⟩
  refine (Function.Bijective.of_comp_iff _ hc).1 ?_
  convert! (hf.tmul he) V h using 1
  funext a
  show ∑ j, tmul (frameMap M f h fun i => a (i, j)) (sectionRes N h (e j)) = _
  refine Eq.trans ?_ (Fintype.sum_prod_type_right _).symm
  refine Finset.sum_congr rfl fun j _ => ?_
  refine (map_sum (tmulRight (sectionRes N h (e j))) _ _).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  exact (smul_tmul_left _ _ _).trans (congrArg (a (i, j) • ·) (res_tmul h (f i) (e j)).symm)

/-- A product of a map with the identity on a combination. -/
theorem tensorMap_app_sum_tmul {κ : Type*} [Fintype κ] (φ : M ⟶ M') {V : X.Opens}
    (m : κ → Γ(M, V)) (n : κ → Γ(N, V)) :
    (tensorMap φ (𝟙 N)).app V (∑ j, tmul (m j) (n j)) = ∑ j, tmul (φ.app V (m j)) (n j) :=
  (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ =>
    ClassicalLanglands.CurveBridge.tensorMap_app_tmul φ (𝟙 N) (m j) (n j))

variable {S : ShortComplex X.Modules}

/-- Tensoring with a module with frames keeps a short exact sequence of modules with frames
short exact. -/
theorem shortExact_tensorObj (hS : S.ShortExact) (h₁ : HasFrames S.X₁) (h₂ : HasFrames S.X₂)
    (h₃ : HasFrames S.X₃) (hN : HasFrames N)
    (w : tensorMap S.f (𝟙 N) ≫ tensorMap S.g (𝟙 N) = 0) :
    (ShortComplex.mk (tensorMap S.f (𝟙 N)) (tensorMap S.g (𝟙 N)) w).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  choose U₁ hx₁ n₁ f₁ hf₁ using h₁
  choose U₂ hx₂ n₂ f₂ hf₂ using h₂
  choose U₃ hx₃ n₃ f₃ hf₃ using h₃
  choose U₀ hx₀ n₀ e he using hN
  let U (x : X) : X.Opens := U₁ x ⊓ U₂ x ⊓ U₃ x ⊓ U₀ x
  have hU (x : X) : x ∈ U x := ⟨⟨⟨hx₁ x, hx₂ x⟩, hx₃ x⟩, hx₀ x⟩
  have l₁ (x : X) : U x ≤ U₁ x := inf_le_left.trans (inf_le_left.trans inf_le_left)
  have l₂ (x : X) : U x ≤ U₂ x := inf_le_left.trans (inf_le_left.trans inf_le_right)
  have l₃ (x : X) : U x ≤ U₃ x := inf_le_left.trans inf_le_right
  let e' (x : X) (j : Fin (n₀ x)) : Γ(N, U x) := sectionRes N inf_le_right (e x j)
  have he' (x : X) : IsFrame N (e' x) := (he x).restrict inf_le_right
  have b₁ (x : X) {V : X.Opens} (h : V ≤ U x) :=
    bijective_sum_tmul ((hf₁ x).restrict (l₁ x)) (he' x) h
  have b₂ (x : X) {V : X.Opens} (h : V ≤ U x) :=
    bijective_sum_tmul ((hf₂ x).restrict (l₂ x)) (he' x) h
  have b₃ (x : X) {V : X.Opens} (h : V ≤ U x) :=
    bijective_sum_tmul ((hf₃ x).restrict (l₃ x)) (he' x) h
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · refine exact_of_locally_exact _ fun W s hs x hx => ?_
    obtain ⟨m, hm⟩ := (b₂ x (inf_le_right : W ⊓ U x ≤ U x)).2
      ((tensorObj S.X₂ N).res inf_le_left s)
    have hg : ∀ j, S.g.app _ (m j) = 0 := by
      have key := (b₃ x (inf_le_right : W ⊓ U x ≤ U x)).1
      refine congrFun (@key (fun j => S.g.app _ (m j)) (fun _ => 0) ?_)
      dsimp only
      refine (tensorMap_app_sum_tmul S.g m _).symm.trans ?_
      refine (congrArg ((tensorMap S.g (𝟙 N)).app _) hm).trans ?_
      refine ((res_app (tensorMap S.g (𝟙 N)) inf_le_left s).symm.trans
        ((congrArg _ hs).trans (map_zero _))).trans (Eq.symm ?_)
      exact Finset.sum_eq_zero fun j _ => map_zero (tmulRight _)
    choose r hr using fun j => exists_app_eq_of_exact hS.exact _ (m j) (hg j)
    refine ⟨W ⊓ U x, inf_le_left, ⟨hx, hU x⟩, ∑ j, tmul (r j) (sectionRes N inf_le_right (e' x j)),
      ?_⟩
    refine (tensorMap_app_sum_tmul S.f r _).trans (Eq.trans ?_ hm)
    simp only [hr]
  · refine Preadditive.mono_of_cancel_zero _ fun {P} ψ hψ => hom_ext _ _ fun W => ?_
    ext s
    let F : TopCat.Sheaf Ab X := ⟨_, (tensorObj S.X₁ N).isSheaf⟩
    refine F.eq_of_locally_eq' (fun x : X => W ⊓ U x) W (fun x => homOfLE inf_le_left)
      (fun x _ => Opens.mem_iSup.2 ⟨x, ‹_›, hU x⟩) _ _ fun x => ?_
    change (tensorObj S.X₁ N).res inf_le_left (ψ.app W s) = (tensorObj S.X₁ N).res inf_le_left 0
    obtain ⟨m, hm⟩ := (b₁ x (inf_le_right : W ⊓ U x ≤ U x)).2
      ((tensorObj S.X₁ N).res inf_le_left (ψ.app W s))
    have hf : ∀ j, S.f.app _ (m j) = 0 := by
      have key := (b₂ x (inf_le_right : W ⊓ U x ≤ U x)).1
      refine congrFun (@key (fun j => S.f.app _ (m j)) (fun _ => 0) ?_)
      dsimp only
      refine (tensorMap_app_sum_tmul S.f m _).symm.trans ?_
      refine (congrArg ((tensorMap S.f (𝟙 N)).app _) hm).trans ?_
      refine ((res_app (tensorMap S.f (𝟙 N)) inf_le_left (ψ.app W s)).symm.trans
        ((congrArg _ congr(($hψ).app W s)).trans (map_zero _))).trans (Eq.symm ?_)
      exact Finset.sum_eq_zero fun j _ => map_zero (tmulRight _)
    refine hm.symm.trans (Eq.trans ?_ (map_zero _).symm)
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [app_injective_of_mono S.f _ ((hf j).trans (map_zero _).symm)]
    exact map_zero (tmulRight _)
  · refine epi_of_locally_surjective _ fun W s x hx => ?_
    obtain ⟨m, hm⟩ := (b₃ x (inf_le_right : W ⊓ U x ≤ U x)).2
      ((tensorObj S.X₃ N).res inf_le_left s)
    choose V hV hxV r hr using fun j =>
      exists_app_eq_res_of_epi S.g (m j) x (⟨hx, hU x⟩ : x ∈ W ⊓ U x)
    let V' : X.Opens := (W ⊓ U x) ⊓ Finset.univ.inf V
    have hV' : V' ≤ W ⊓ U x := inf_le_left
    have hle (j) : V' ≤ V j := inf_le_right.trans (Finset.inf_le (Finset.mem_univ j))
    have hxV' : x ∈ V' := ⟨⟨hx, hU x⟩, by
      rw [Opens.coe_finset_inf]
      simpa using hxV⟩
    refine ⟨V', hV'.trans inf_le_left, hxV',
      ∑ j, tmul (S.X₂.res (hle j) (r j)) (sectionRes N (hV'.trans inf_le_right) (e' x j)), ?_⟩
    refine (tensorMap_app_sum_tmul S.g _ _).trans ?_
    refine Eq.trans ?_ (res_res inf_le_left hV' s)
    refine Eq.trans ?_ (congrArg (fun t => (tensorObj S.X₃ N).res hV' t) hm)
    refine Eq.trans ?_ (map_sum (sectionRes (tensorObj S.X₃ N) hV') _ _).symm
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Eq.trans ?_ (res_tmul hV' (m j) _).symm
    rw [← res_app, hr, res_res]
    exact congrArg (tmul _) (sectionRes_sectionRes N inf_le_right hV' (e' x j)).symm

end AlgebraicGeometry.Scheme.Modules
