import Canon.ClassicalLanglands.RelativeForms
import Canon.ClassicalLanglands.TensorConnection
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Localization
import Canon.Lemmas.ClassicalLanglands.DeRham.Coordinates
import Canon.Lemmas.ClassicalLanglands.FlasqueModules
import Canon.Lemmas.ClassicalLanglands.SixOperations.CechResolution

/-!
# Forms along a factor with a global frame

Let global vector fields on `X` restrict to a basis of the vector fields on every open. Then a
form of degree `i` along `p : Z ⟶ X` with values in `N` on `V` is the family of its values on the
increasing `i`-tuples of the frame, sections of `N` on `V`. So taking forms is exact.

## Main results

* `ClassicalLanglands.RelativeForm.frameEquiv`: forms in a frame.
* `ClassicalLanglands.preservesHomology_relativeForms`: exactness.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

section Exact

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}

/-- In an exact complex of sheaves of modules a cycle is near every point a boundary. -/
theorem exists_local_preimage_of_exact {S : ShortComplex (SheafOfModules.{u} R)} (hS : S.Exact)
    (U : Opens T) (s : S.X₂.val.obj (op U)) (hs : S.g.val.app (op U) s = 0) (x : T) (hx : x ∈ U) :
    ∃ (V : Opens T) (hV : V ≤ U), x ∈ V ∧
      ∃ t : S.X₁.val.obj (op V), S.f.val.app (op V) t = resHom S.X₂ hV s := by
  let G := sectionsAt (R := R) U
  have hker : ∃ k : (kernel S.g).val.obj (op U), (kernel.ι S.g).val.app (op U) k = s := by
    have h : (S.map G).g s = 0 := hs
    have hl : IsLimit ((KernelFork.ofι (kernel.ι S.g) (kernel.condition S.g)).map G) :=
      KernelFork.mapIsLimit _ (kernelIsKernel S.g) G
    let c := ShortComplex.mk (G.map (kernel.ι S.g)) (G.map S.g)
      (by rw [← G.map_comp, kernel.condition, G.map_zero])
    exact (ShortComplex.ab_exact_iff c).1 (c.exact_of_f_is_kernel hl) s hs
  obtain ⟨k, hk⟩ := hker
  rw [S.exact_iff_epi_kernel_lift] at hS
  have : Epi ((SheafOfModules.toSheaf R).map (kernel.lift S.g S.f S.zero)) :=
    Scheme.Modules.epi_toSheaf_map R _
  obtain ⟨V, hV, ⟨t, ht⟩, hxV⟩ := (TopCat.Presheaf.isLocallySurjective_iff _).1
    ((Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u}
      ((SheafOfModules.toSheaf R).map (kernel.lift S.g S.f S.zero))).2 this) U k x hx
  refine ⟨V, hV, hxV, t, ?_⟩
  refine (congr(($(kernel.lift_ι S.g S.f S.zero)).val.app (op V) t)).symm.trans ?_
  refine (congrArg ((kernel.ι S.g).val.app (op V)) ht).trans ?_
  exact (PresheafOfModules.naturality_apply (kernel.ι S.g).val (homOfLE hV).op k).trans
    (congrArg (S.X₂.val.map (homOfLE hV).op) hk)

end Exact

variable {k : Type u} [CommRing k] {X Z : Over (Spec (CommRingCat.of k))} {n : ℕ}
  (F : Fin n → vectorFields X ⊤)
  (hF : ∀ U : X.left.Opens, Function.Bijective fun a : Fin n → Γ(X.left, U) =>
    ∑ j, a j • restrictVectorField (le_top : U ≤ ⊤) (F j))

attribute [local instance] sectionsAlgebra

/-- Combinations of the frame. -/
def frameCombination (U : X.left.Opens) :
    (Fin n → Γ(X.left, U)) →ₗ[Γ(X.left, U)] vectorFields X U :=
  Fintype.linearCombination Γ(X.left, U) fun j => restrictVectorField le_top (F j)

omit hF in
/-- The combination of a family of functions. -/
theorem frameCombination_apply (U : X.left.Opens) (a : Fin n → Γ(X.left, U)) :
    frameCombination F U a = ∑ j, a j • restrictVectorField le_top (F j) :=
  Fintype.linearCombination_apply _ _ _

include hF in
/-- The combinations exhaust the vector fields, uniquely. -/
theorem frameCombination_bijective (U : X.left.Opens) :
    Function.Bijective (frameCombination F U) :=
  funext (frameCombination_apply F U) ▸ hF U

/-- The frame on an open, as a basis. -/
def frameBasis (U : X.left.Opens) : Module.Basis (Fin n) Γ(X.left, U) (vectorFields X U) :=
  (Pi.basisFun Γ(X.left, U) (Fin n)).map
    (LinearEquiv.ofBijective (frameCombination F U) (frameCombination_bijective F hF U))

/-- The basis vectors are the restrictions of the frame. -/
theorem frameBasis_apply (U : X.left.Opens) (j : Fin n) :
    frameBasis F hF U j = restrictVectorField le_top (F j) := by
  classical
  rw [frameBasis, Module.Basis.map_apply, LinearEquiv.ofBijective_apply, Pi.basisFun_apply,
    frameCombination, Fintype.linearCombination_apply_single, one_smul]

variable {p : Z ⟶ X} {N N' : Z.left.Modules} {i : ℕ} {V V' : Z.left.Opens}

/-- The domain of the whole open, over the whole of `X`. -/
abbrev fullDomain (p : Z ⟶ X) (V : Z.left.Opens) : FormDomain p V :=
  .mk ⊤ V le_rfl fun _ _ => trivial

/-- The tuple of the frame of an increasing tuple of indices. -/
abbrev frameTuple (U : X.left.Opens) (s : Set.powersetCard (Fin n) i) :
    Fin i → vectorFields X U :=
  fun j => restrictVectorField le_top (F (Set.powersetCard.ofFinEmbEquiv.symm s j))

omit hF in
/-- Restricted vector fields of an updated tuple. -/
theorem restrictVectorField_update {U U' : X.left.Opens} (hb : U' ≤ U)
    (w : Fin i → vectorFields X U) (l : Fin i) (z : vectorFields X U) [DecidableEq (Fin i)] :
    (fun j => restrictVectorField hb (Function.update w l z j)) =
      Function.update (fun j => restrictVectorField hb (w j)) l (restrictVectorField hb z) :=
  funext fun j => Function.apply_update (fun _ => restrictVectorField hb) w l z j

/-- An alternating map of the vector fields on a smaller open, on those of a larger one. -/
def restrictAlternating {U U' : X.left.Opens} (hb : U' ≤ U) {W : Z.left.Opens}
    (h' : W ≤ p.left ⁻¹ᵁ U') (h : W ≤ p.left ⁻¹ᵁ U)
    (θ : vectorFields X U' [⋀^Fin i]→ₗ[Γ(X.left, U')] PullSections p N h') :
    vectorFields X U [⋀^Fin i]→ₗ[Γ(X.left, U)] PullSections p N h where
  toFun w := θ fun j => restrictVectorField hb (w j)
  map_update_add' {_} w l x y :=
    have e : restrictVectorField hb (x + y) = restrictVectorField hb x + restrictVectorField hb y :=
      Subtype.ext (map_add (restrictOperators X hb) x.1 y.1)
    (congrArg θ ((restrictVectorField_update hb w l (x + y)).trans
        (congrArg (Function.update _ l) e))).trans
      ((θ.map_update_add _ l _ _).trans (congrArg₂ (· + ·)
        (congrArg θ (restrictVectorField_update hb w l x)).symm
        (congrArg θ (restrictVectorField_update hb w l y)).symm))
  map_update_smul' {_} w l a x :=
    (congrArg θ ((restrictVectorField_update hb w l (a • x)).trans
        (congrArg (Function.update _ l) (ConnectionAlong.restrictVectorField_smul hb a x)))).trans
      ((θ.map_update_smul _ l _ _).trans
        ((congrArg (fun r : Γ(Z.left, W) => HSMul.hSMul (β := PullSections p N h') r _)
          (ConnectionAlong.pullSection_restrict hb h' a)).trans
            (congrArg (fun q : PullSections p N h => a • q)
              (congrArg θ (restrictVectorField_update hb w l x)).symm)))
  map_eq_zero_of_eq' _ _ _ hab hne :=
    θ.map_eq_zero_of_eq _ (congrArg (restrictVectorField hb) hab) hne

/-- Families of sections on the tuples of the frame, on one domain. -/
def frameData (c : Set.powersetCard (Fin n) i → Γ(N, V)) (D : FormDomain p V)
    (s : Set.powersetCard (Fin n) i) : PullSections p N D.le_preimage :=
  restrictModuleSection N D.le (c s)

/-- The value on a domain of the form given by families of sections. -/
def ofFrameAt (c : Set.powersetCard (Fin n) i → Γ(N, V)) (D : FormDomain p V) :
    vectorFields X D.base [⋀^Fin i]→ₗ[Γ(X.left, D.base)] PullSections p N D.le_preimage :=
  (DeRhamForm.formCoords (frameBasis F hF D.base) i).symm (frameData c D)

/-- The value on a tuple of the frame. -/
theorem ofFrameAt_frame (c : Set.powersetCard (Fin n) i → Γ(N, V)) (D : FormDomain p V)
    (s : Set.powersetCard (Fin n) i) :
    ofFrameAt F hF c D (frameTuple F D.base s) = frameData c D s := by
  refine Eq.trans ?_ (congrFun ((DeRhamForm.formCoords (frameBasis F hF D.base) i).apply_symm_apply
    (frameData c D)) s)
  rw [DeRhamForm.formCoords_apply]
  exact congrArg _ (funext fun j => (frameBasis_apply F hF _ _).symm)

/-- The values commute with restriction. -/
theorem res_ofFrameAt (c : Set.powersetCard (Fin n) i → Γ(N, V)) (D D' : FormDomain p V)
    (hb : D'.base ≤ D.base) (hd : D'.dom ≤ D.dom) (v : Fin i → vectorFields X D.base) :
    PullSections.res D'.le_preimage hd (ofFrameAt F hF c D v) =
      ofFrameAt F hF c D' fun j => restrictVectorField hb (v j) := by
  have hle : D'.dom ≤ p.left ⁻¹ᵁ D.base := hd.trans D.le_preimage
  let ρ : PullSections p N D.le_preimage →ₗ[Γ(X.left, D.base)] PullSections p N hle :=
    { PullSections.res hle hd with
      map_smul' := fun a s => PullSections.res_pullSmul hle hd a s }
  suffices h : ρ.compAlternatingMap (ofFrameAt F hF c D) =
      restrictAlternating hb D'.le_preimage hle (ofFrameAt F hF c D') from DFunLike.congr_fun h v
  refine (DeRhamForm.formCoords (frameBasis F hF D.base) i).injective (funext fun s => ?_)
  refine (DeRhamForm.formCoords_apply _ i _ s).trans
    (Eq.trans ?_ (DeRhamForm.formCoords_apply _ i _ s).symm)
  have e : (frameBasis F hF D.base) ∘ Set.powersetCard.ofFinEmbEquiv.symm s =
      frameTuple F D.base s := funext fun j => frameBasis_apply F hF _ _
  refine ((congrArg (ρ.compAlternatingMap (ofFrameAt F hF c D)) e).trans
    ((congrArg ρ (ofFrameAt_frame F hF c D s)).trans ?_)).trans
      (congrArg (restrictAlternating hb D'.le_preimage hle (ofFrameAt F hF c D')) e).symm
  refine (Scheme.Modules.res_res D.le hd (c s)).trans ?_
  exact (ofFrameAt_frame F hF c D' s).symm.trans
    (congrArg (ofFrameAt F hF c D') (funext fun j => (restrictVectorField_trans le_top hb _).symm))

/-- The form given by families of sections on the increasing tuples of the frame. -/
def RelativeForm.ofFrame (c : Set.powersetCard (Fin n) i → Γ(N, V)) : RelativeForm p N i V :=
  ⟨ofFrameAt F hF c, res_ofFrameAt F hF c⟩

/-- The values of a form on the increasing tuples of the frame. -/
def RelativeForm.frameValues (η : RelativeForm p N i V) (s : Set.powersetCard (Fin n) i) :
    Γ(N, V) :=
  η.eval (fullDomain p V) (frameTuple F ⊤ s)

/-- Forms in a frame. -/
def RelativeForm.frameEquiv :
    RelativeForm p N i V ≃+ (Set.powersetCard (Fin n) i → Γ(N, V)) where
  toFun η := η.frameValues F
  invFun := RelativeForm.ofFrame F hF
  left_inv η := by
    refine RelativeForm.ext fun D v => DFunLike.congr_fun ?_ v
    apply (DeRhamForm.formCoords (frameBasis F hF D.base) i).injective
    refine ((DeRhamForm.formCoords (frameBasis F hF D.base) i).apply_symm_apply _).trans ?_
    funext s
    rw [DeRhamForm.formCoords_apply]
    refine (η.res_eval (fullDomain p V) D le_top D.le _).trans
      (congrArg (η.eval D) (funext fun j => ?_))
    rw [Function.comp_apply, frameBasis_apply]
    exact restrictVectorField_trans le_rfl le_top _
  right_inv c := funext fun s =>
    (ofFrameAt_frame F hF c (fullDomain p V) s).trans (Scheme.Modules.res_self (c s))
  map_add' _ _ := rfl

omit hF in
/-- Values on the frame commute with maps of the values. -/
theorem RelativeForm.frameValues_mapValues (φ : N ⟶ N') (η : RelativeForm p N i V)
    (s : Set.powersetCard (Fin n) i) :
    (RelativeForm.mapValues φ η).frameValues F s = (φ.app V).hom (η.frameValues F s) :=
  rfl

omit hF in
/-- Values on the frame commute with restriction. -/
theorem RelativeForm.frameValues_restrict (h : V' ≤ V) (η : RelativeForm p N i V)
    (s : Set.powersetCard (Fin n) i) :
    (RelativeForm.restrict h η).frameValues F s = restrictModuleSection N h (η.frameValues F s) :=
  ((η.res_eval (fullDomain p V) ((fullDomain p V').map h) le_rfl h _).trans
    (congrArg (η.eval ((fullDomain p V').map h))
      (funext fun _ => restrictVectorField_trans le_top le_rfl _))).symm

include hF in
/-- Forms along a factor with a global frame keep exactness. -/
theorem exact_map_relativeForms (p : Z ⟶ X) (i : ℕ) {S : ShortComplex Z.left.Modules}
    (hS : S.Exact) : (S.map (relativeForms p i)).Exact := by
  refine exact_of_locally_exact _ fun U (η : RelativeForm p S.X₂ i U) hη x hx => ?_
  classical
  have hv (s : Set.powersetCard (Fin n) i) :
      S.g.val.app (op U) (η.frameValues F s) = 0 :=
    congrArg (fun θ : RelativeForm p S.X₃ i U => θ.frameValues F s) hη
  choose W hW hxW t ht using fun s => exists_local_preimage_of_exact hS U _ (hv s) x hx
  let W₀ : Z.left.Opens := U ⊓ (Finset.univ.inf W)
  have hW₀ (s : Set.powersetCard (Fin n) i) : W₀ ≤ W s :=
    inf_le_right.trans (Finset.inf_le (Finset.mem_univ s))
  have hi : ∀ A : Finset (Set.powersetCard (Fin n) i), x ∈ A.inf W := fun A => by
    induction A using Finset.cons_induction with
    | empty => trivial
    | cons s A hs ih => rw [Finset.inf_cons]; exact ⟨hxW s, ih⟩
  have hxW₀ : x ∈ W₀ := ⟨hx, hi _⟩
  refine ⟨W₀, inf_le_left, hxW₀,
    RelativeForm.ofFrame F hF fun s => restrictModuleSection S.X₁ (hW₀ s) (t s), ?_⟩
  apply (RelativeForm.frameEquiv F hF).injective
  funext s
  change (RelativeForm.mapValues S.f _).frameValues F s =
    (RelativeForm.restrict inf_le_left η).frameValues F s
  rw [RelativeForm.frameValues_mapValues, RelativeForm.frameValues_restrict]
  refine (congrArg (S.f.app W₀).hom
    (congrFun ((RelativeForm.frameEquiv F hF).apply_symm_apply _) s)).trans ?_
  refine (PresheafOfModules.naturality_apply S.f.val (homOfLE (hW₀ s)).op (t s)).trans ?_
  refine (congrArg (S.X₂.val.map (homOfLE (hW₀ s)).op) (ht s)).trans ?_
  exact Scheme.Modules.res_res (hW s) (hW₀ s) _

include hF in
/-- Forms along a factor with a global frame are exact. -/
theorem preservesHomology_relativeForms (p : Z ⟶ X) (i : ℕ) :
    (relativeForms p i).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun _ hS => exact_map_relativeForms F hF p i hS

end ClassicalLanglands

end
