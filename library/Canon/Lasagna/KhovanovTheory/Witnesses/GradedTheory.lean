/-
The lasagna algebra of colourings over the field with two elements, graded by polynomial degree.
-/
import Canon.Lasagna.KhovanovTheory.Witnesses.ColouringDegree
import Canon.Lemmas.Lasagna.GradedColourings

/-!
# The graded lasagna algebra of colourings with two colours

Over the field with two elements the sums over the colourings of surfaces respect the filtration of
functions by their quantum degree.  On the quotients of the filtration they give a lasagna algebra
for `N = 2`, in which links are not seen to be knotted: the homology of a link is a tensor power of
that of the unknot.

## Main definitions

* `Lasagna.colourSymbol K p`, `Lasagna.colourLift K p`: the class of a function in the quotient of
  quantum degree `p.2`, and a function of every class.
* `Lasagna.gradedColourTheory`: the lasagna algebra.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set AlgebraicTopology FloerLinks.ColouringTheory KhovanovStudies.LasagnaOne

noncomputable section

namespace Lasagna

/-- A quotient of submodules has linear representatives, and the class extends to the module. -/
theorem exists_symbol_lift {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (A B : Submodule k V) :
    ∃ (s : V →ₗ[k] A ⧸ B.submoduleOf A) (r : (A ⧸ B.submoduleOf A) →ₗ[k] V),
      (∀ x, r x ∈ A ∧ s (r x) = x) ∧ ∀ f ∈ A, s f = 0 ↔ f ∈ B := by
  obtain ⟨s, hs⟩ := LinearMap.exists_extend (B.submoduleOf A).mkQ
  obtain ⟨r, hr⟩ := (B.submoduleOf A).mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ _)
  have hs' (f : A) : s f = (B.submoduleOf A).mkQ f := LinearMap.congr_fun hs f
  refine ⟨s, A.subtype ∘ₗ r, fun x => ⟨(r x).2, (hs' _).trans (LinearMap.congr_fun hr x)⟩,
    fun f hf => ?_⟩
  rw [hs' ⟨f, hf⟩, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rfl

/-- The functions of colourings of a link. -/
abbrev ColourFunction (K : SphereLink) : Type := LocallyConstant K.carrier (ZMod 2) → ZMod 2

/-- The functions of quantum degree `p.2` up to functions of lower degree. -/
def ColourClass (K : SphereLink) (p : ℤ × ℤ) : Type :=
  colourPart K p ⧸ (colourPart K (p - (0, 1))).submoduleOf (colourPart K p)

instance (K : SphereLink) (p : ℤ × ℤ) : AddCommGroup (ColourClass K p) :=
  inferInstanceAs (AddCommGroup (_ ⧸ Submodule.submoduleOf _ _))

instance (K : SphereLink) (p : ℤ × ℤ) : Module (ZMod 2) (ColourClass K p) :=
  inferInstanceAs (Module (ZMod 2) (_ ⧸ Submodule.submoduleOf _ _))

/-- The class of a function of quantum degree `p.2`. -/
def colourSymbol (K : SphereLink) (p : ℤ × ℤ) : ColourFunction K →ₗ[ZMod 2] ColourClass K p :=
  (exists_symbol_lift (colourPart K p) (colourPart K (p - (0, 1)))).choose

/-- A function of a class. -/
def colourLift (K : SphereLink) (p : ℤ × ℤ) : ColourClass K p →ₗ[ZMod 2] ColourFunction K :=
  (exists_symbol_lift (colourPart K p) (colourPart K (p - (0, 1)))).choose_spec.choose

variable {K K' : SphereLink} {p q : ℤ × ℤ} {f g : ColourFunction K}

theorem colourLift_mem (x : ColourClass K p) : colourLift K p x ∈ colourPart K p :=
  ((exists_symbol_lift (colourPart K p) (colourPart K (p - (0, 1)))).choose_spec.choose_spec.1 x).1

theorem colourSymbol_lift (x : ColourClass K p) : colourSymbol K p (colourLift K p x) = x :=
  ((exists_symbol_lift (colourPart K p) (colourPart K (p - (0, 1)))).choose_spec.choose_spec.1 x).2

theorem colourSymbol_eq_zero_iff (hf : f ∈ colourPart K p) :
    colourSymbol K p f = 0 ↔ f ∈ colourPart K (p - (0, 1)) :=
  (exists_symbol_lift (colourPart K p) (colourPart K (p - (0, 1)))).choose_spec.choose_spec.2 f hf

theorem colourSymbol_eq_iff (hf : f ∈ colourPart K p) (hg : g ∈ colourPart K p) :
    colourSymbol K p f = colourSymbol K p g ↔ f - g ∈ colourPart K (p - (0, 1)) := by
  rw [← sub_eq_zero, ← map_sub, colourSymbol_eq_zero_iff (sub_mem hf hg)]

/-- Every class is that of a function. -/
theorem exists_colourSymbol_eq (x : ColourClass K p) :
    ∃ f ∈ colourPart K p, colourSymbol K p f = x :=
  ⟨_, colourLift_mem x, colourSymbol_lift x⟩

variable {ι : Type} [Fintype ι] {L : ι → SphereLink} {T : SphereLink}

/-- **The class of a sum over colourings** depends on the classes of the functions only. -/
theorem colourSymbol_stateSum (D : Diagram L T) {d : ι → ℤ × ℤ} {u u' : ∀ i, ColourFunction (L i)}
    (hu : ∀ i, u i ∈ colourPart (L i) (d i)) (hu' : ∀ i, u' i ∈ colourPart (L i) (d i))
    (h : ∀ i, colourSymbol (L i) (d i) (u i) = colourSymbol (L i) (d i) (u' i)) :
    colourSymbol T (D.surface.degree 2 d) (stateSum D u) =
      colourSymbol T (D.surface.degree 2 d) (stateSum D u') := by
  classical
  have hM (v : ∀ i, ColourFunction (L i)) : colourSum D (0 : ι → ℤ × ℤ) v = stateSum D v :=
    (colourSum_apply D 0 v).trans (if_pos fun i _ hi => absurd hi (by simp))
  have key (s : Finset ι) : colourSymbol T (D.surface.degree 2 d) (stateSum D (s.piecewise u' u)) =
      colourSymbol T (D.surface.degree 2 d) (stateSum D u) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | insert i s hi ih =>
      have hi' : s.piecewise u' u = Function.update (s.piecewise u' u) i (u i) := by
        rw [← Finset.piecewise_eq_of_notMem s u' u hi, Function.update_eq_self]
      have hmem : stateSum D (Function.update (s.piecewise u' u) i (u' i - u i)) ∈
          colourPart T (D.surface.degree 2 d - (0, 1)) := by
        convert stateSum_mem_colourPart D (d := d - Pi.single i (0, 1)) fun j => ?_ using 2
        · simp only [Surface.degree, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single',
            Finset.mem_univ, if_true]
          abel
        · rcases eq_or_ne j i with rfl | hj
          · rw [Function.update_self, Pi.sub_apply, Pi.single_eq_same]
            exact (colourSymbol_eq_iff (hu' j) (hu j)).1 (h j).symm
          · rw [Function.update_of_ne hj, Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero]
            by_cases hs : j ∈ s
            · rw [Finset.piecewise_eq_of_mem _ _ _ hs]
              exact hu' j
            · rw [Finset.piecewise_eq_of_notMem _ _ _ hs]
              exact hu j
      have hz := (colourSymbol_eq_zero_iff (colourPart_mono T (by simp) (by simp) hmem)).2 hmem
      rw [← hM, MultilinearMap.map_update_sub, map_sub, sub_eq_zero, ← hi', hM, hM] at hz
      rw [Finset.piecewise_insert, hz, ih]
  rw [← key Finset.univ, Finset.piecewise_univ]

/-- The map of a diagram on classes of functions of colourings. -/
def colourEvaluation (D : Diagram L T) (d : ι → ℤ × ℤ) :
    MultilinearMap (ZMod 2) (fun i => ColourClass (L i) (d i))
      (ColourClass T (D.surface.degree 2 d)) :=
  (colourSymbol T _).compMultilinearMap
    ((colourSum D 0).compLinearMap fun i => colourLift (L i) (d i))

/-- It is the class of the sum over the colourings. -/
theorem colourEvaluation_apply (D : Diagram L T) {d : ι → ℤ × ℤ}
    (v : ∀ i, ColourClass (L i) (d i)) : colourEvaluation D d v =
      colourSymbol T _ (stateSum D fun i => colourLift (L i) (d i) (v i)) :=
  congrArg (colourSymbol T _) ((colourSum_apply D 0 _).trans
    (if_pos fun i _ hi => absurd hi (by simp)))

/-- The value on classes of given functions. -/
theorem colourEvaluation_eq (D : Diagram L T) {d : ι → ℤ × ℤ} (v : ∀ i, ColourClass (L i) (d i))
    {u : ∀ i, ColourFunction (L i)} (hu : ∀ i, u i ∈ colourPart (L i) (d i))
    (h : ∀ i, colourSymbol (L i) (d i) (u i) = v i) :
    colourEvaluation D d v = colourSymbol T _ (stateSum D u) :=
  (colourEvaluation_apply D v).trans (colourSymbol_stateSum D (fun i => colourLift_mem (v i)) hu
    fun i => (colourSymbol_lift (v i)).trans (h i).symm)

/-- The class in the sum of all bidegrees depends on the bidegree and the function. -/
theorem of_colourSymbol (hpq : p = q) (f : ColourFunction K) :
    DirectSum.of (ColourClass K) p (colourSymbol K p f) =
      DirectSum.of (ColourClass K) q (colourSymbol K q f) := by
  rw [hpq]

/-- Functions of colourings carried along a diffeomorphism. -/
abbrev colourMove {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hK : K.IsMappedTo g K') :
    ColourFunction K ≃ₗ[ZMod 2] ColourFunction K' :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (pullback (ZMod 2) g hK)

theorem colourMove_mem {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hK : K.IsMappedTo g K') :
    colourMove hK f ∈ colourPart K' p ↔ f ∈ colourPart K p := by
  unfold colourPart
  rw [componentCount_of_isMappedTo hK]
  split_ifs
  · refine ⟨fun h => ?_, fun h =>
      comp_mem_lowDegree (AddMonoidHom.mk' (pullback (ZMod 2) g hK) fun _ _ => rfl) h⟩
    convert comp_mem_lowDegree (AddMonoidHom.mk' (pullback (ZMod 2) g hK).symm fun _ _ => rfl) h
      using 1
    exact funext fun c => congrArg f ((pullback (ZMod 2) g hK).apply_symm_apply c).symm
  · exact (colourMove hK).map_eq_zero_iff

/-- A map that respects the degrees takes functions of one class to functions of one class. -/
theorem colourSymbol_map (φ : ColourFunction K →ₗ[ZMod 2] ColourFunction K')
    (hφ : ∀ p, ∀ f ∈ colourPart K p, φ f ∈ colourPart K' p) (hf : f ∈ colourPart K p) :
    colourSymbol K' p (φ (colourLift K p (colourSymbol K p f))) = colourSymbol K' p (φ f) := by
  have h := colourLift_mem (colourSymbol K p f)
  rw [colourSymbol_eq_iff (hφ p _ h) (hφ p _ hf), ← map_sub]
  exact hφ _ _ ((colourSymbol_eq_iff h hf).1 (colourSymbol_lift _))

/-- Classes of functions carried along a diffeomorphism. -/
def colourTransport {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hK : K.IsMappedTo g K') (p : ℤ × ℤ) :
    ColourClass K p ≃ₗ[ZMod 2] ColourClass K' p :=
  have h (p f) (hf : f ∈ colourPart K' p) : (colourMove hK).symm f ∈ colourPart K p :=
    (colourMove_mem hK).1 (((colourMove hK).apply_symm_apply f).symm ▸ hf)
  LinearEquiv.ofLinearMap (colourSymbol K' p ∘ₗ (colourMove hK).toLinearMap ∘ₗ colourLift K p)
    (colourSymbol K p ∘ₗ (colourMove hK).symm.toLinearMap ∘ₗ colourLift K' p)
    (LinearMap.ext fun x => (colourSymbol_map (colourMove hK).toLinearMap
      (fun _ _ => (colourMove_mem hK).2) (h p _ (colourLift_mem x))).trans
        ((congrArg _ ((colourMove hK).apply_symm_apply _)).trans (colourSymbol_lift x)))
    (LinearMap.ext fun x => (colourSymbol_map (colourMove hK).symm.toLinearMap h
      ((colourMove_mem hK).2 (colourLift_mem x))).trans
        ((congrArg _ ((colourMove hK).symm_apply_apply _)).trans (colourSymbol_lift x)))

/-- The class of a function is carried to that of the function that is carried. -/
theorem colourTransport_symbol {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hK : K.IsMappedTo g K') (hf : f ∈ colourPart K p) :
    colourTransport hK p (colourSymbol K p f) = colourSymbol K' p (colourMove hK f) :=
  colourSymbol_map (colourMove hK).toLinearMap (fun _ _ => (colourMove_mem hK).2) hf

/-- Signs do not matter over the field with two elements. -/
theorem units_zsmul_eq_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (ε : ℤˣ) (x : M) :
    (ε : ℤ) • x = x := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [Units.val_one, one_smul]
  · rw [Units.val_neg, Units.val_one, neg_one_smul, ZModModule.neg_eq_self]

/-- The identity carries every class to itself. -/
theorem colourTransport_refl (hK : K.IsMappedTo (Diffeomorph.refl (𝓡 3)
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) K) (x : ColourClass K p) :
    colourTransport hK p x = x := by
  obtain ⟨f, hf, rfl⟩ := exists_colourSymbol_eq x
  rw [colourTransport_symbol hK hf]
  exact congrArg (colourSymbol K p) (funext fun c =>
    congrArg f (LocallyConstant.ext fun _ => rfl))

/-- A composite carries classes in two steps. -/
theorem colourTransport_trans {g g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {K'' : SphereLink} (hK : K.IsMappedTo g K')
    (hK' : K'.IsMappedTo g' K'') (hK'' : K.IsMappedTo (g.trans g') K'') (x : ColourClass K p) :
    colourTransport hK'' p x = colourTransport hK' p (colourTransport hK p x) := by
  obtain ⟨f, hf, rfl⟩ := exists_colourSymbol_eq x
  rw [colourTransport_symbol hK'' hf, colourTransport_symbol hK hf,
    colourTransport_symbol hK' ((colourMove_mem hK).2 hf)]
  exact congrArg (colourSymbol K'' p) (funext fun c =>
    congrArg f (LocallyConstant.ext fun _ => rfl))

/-- An insertion has the composite map. -/
theorem of_colourEvaluation_insertion {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink} (D₁ : Diagram L₁ K)
    (D₂ : Diagram (fun i : Option ι₂ => i.elim K L₂) T) (D : Diagram (Sum.elim L₁ L₂) T)
    (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface) (d₁ : ι₁ → ℤ × ℤ) (d₂ : ι₂ → ℤ × ℤ)
    (v₁ : ∀ i, ColourClass (L₁ i) (d₁ i)) (v₂ : ∀ i, ColourClass (L₂ i) (d₂ i)) :
    DirectSum.of (ColourClass T) (D.surface.degree 2 (Sum.elim d₁ d₂))
        (colourEvaluation D (Sum.elim d₁ d₂) fun i => match i with
          | .inl j => v₁ j
          | .inr j => v₂ j) =
      DirectSum.of (ColourClass T)
        (D₂.surface.degree 2 fun i : Option ι₂ => i.elim (D₁.surface.degree 2 d₁) d₂)
        (colourEvaluation D₂ (fun i : Option ι₂ => i.elim (D₁.surface.degree 2 d₁) d₂)
          fun i => match i with
          | none => colourEvaluation D₁ d₁ v₁
          | some j => v₂ j) := by
  have hdeg : D.surface.degree 2 (Sum.elim d₁ d₂) =
      D₂.surface.degree 2 fun i : Option ι₂ => i.elim (D₁.surface.degree 2 d₁) d₂ := by
    simp only [Surface.degree, ShiftedTheory.eulerCharacteristic_insertion D₁ D₂ D h,
      Fintype.sum_sum_type, Fintype.sum_option, Sum.elim_inl, Sum.elim_inr, Option.elim_none,
      Option.elim_some, mul_add, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
    constructor <;> ring
  let u : ∀ i : Option ι₂, ColourFunction (i.elim K L₂) := fun i => match i with
    | none => stateSum D₁ fun i => colourLift (L₁ i) (d₁ i) (v₁ i)
    | some j => colourLift (L₂ j) (d₂ j) (v₂ j)
  rw [colourEvaluation_apply, colourEvaluation_eq D₂ (u := u)]
  · refine (of_colourSymbol hdeg _).trans (congrArg _ (congrArg _ (funext fun c => ?_)))
    refine Eq.trans ?_ (stateSum_insertion D₁ D₂ D h (fun i => colourLift (L₁ i) (d₁ i) (v₁ i))
      (fun i => colourLift (L₂ i) (d₂ i) (v₂ i)) c)
    congr 1
    funext i
    rcases i with i | i <;> rfl
  · rintro (_ | i)
    exacts [stateSum_mem_colourPart D₁ fun i => colourLift_mem (v₁ i), colourLift_mem (v₂ i)]
  · rintro (_ | i)
    exacts [(colourEvaluation_apply D₁ v₁).symm, colourSymbol_lift (v₂ i)]

/-- The maps of diagrams commute with diffeomorphisms. -/
theorem of_colourEvaluation_natural {ι' : Type} [Fintype ι'] {L' : ι' → SphereLink}
    {T' : SphereLink} (D : Diagram L T) (D' : Diagram L' T')
    (f : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4)) (e : ι ≃ ι')
    {g : ι → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {g₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hG : IsCarriedTo f e g D.ball L D.surface D'.ball L' D'.surface)
    (hfg₀ : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, f p = g₀ p) (hT : T.IsMappedTo g₀ T')
    (d : ι → ℤ × ℤ) (d' : ι' → ℤ × ℤ) (v : ∀ i, ColourClass (L i) (d i))
    (v' : ∀ i, ColourClass (L' i) (d' i))
    (h : ∀ i, DirectSum.of (ColourClass (L' (e i))) (d' (e i)) (v' (e i)) =
      DirectSum.of (ColourClass (L' (e i))) (d i)
        (colourTransport (hG.2.2.2.2.2.2 i) (d i) (v i))) :
    DirectSum.of (ColourClass T') (D'.surface.degree 2 d') (colourEvaluation D' d' v') =
      DirectSum.of (ColourClass T') (D.surface.degree 2 d)
        (colourTransport hT _ (colourEvaluation D d v)) := by
  by_cases h0 : ∃ i, v i = 0
  · obtain ⟨i, hi⟩ := h0
    have hi' : v' (e i) = 0 := DirectSum.of_injective (β := ColourClass (L' (e i))) _
      ((h i).trans (by rw [hi, map_zero, map_zero, map_zero]))
    rw [MultilinearMap.map_coord_zero _ i hi, MultilinearMap.map_coord_zero _ (e i) hi', map_zero,
      map_zero, map_zero]
  rw [not_exists] at h0
  obtain rfl : d = fun i => d' (e i) := by
    funext i
    rcases (DFinsupp.single_eq_single_iff (β := ColourClass (L' (e i))) _ _ _ _).1 (h i) with
      hd | hz
    · exact hd.1.symm
    · exact absurd ((LinearEquiv.map_eq_zero_iff _).1 hz.2) (h0 i)
  have hL := hG.2.2.2.2.2.2
  have hv (i : ι) : v' (e i) = colourTransport (hL i) (d' (e i)) (v i) :=
    DirectSum.of_injective (β := ColourClass (L' (e i))) _ (h i)
  let u : ∀ i, ColourFunction (L i) := fun i =>
    (colourMove (hL i)).symm (colourLift (L' (e i)) (d' (e i)) (v' (e i)))
  have hu (i : ι) : u i ∈ colourPart (L i) (d' (e i)) := (colourMove_mem (hL i)).1
    (((colourMove (hL i)).apply_symm_apply _).symm ▸ colourLift_mem (v' (e i)))
  have hs (i : ι) : colourSymbol (L i) (d' (e i)) (u i) = v i :=
    (colourTransport (hL i) (d' (e i))).symm_apply_eq.2 (hv i)
  have key : (stateSum D' fun j => colourLift (L' j) (d' j) (v' j)) =
      colourMove hT (stateSum D u) := by
    funext c'
    refine (stateSum_congr D D' f f.continuous f.injective.injOn hG.1 e (fun i => g i)
      (fun i => (g i).continuous)
      (fun i p hp => (image_carrier (hL i)).subset ⟨p, hp, rfl⟩)
      (fun i p _ => hG.2.2.2.2.1 i p) g₀ g₀.continuous (image_carrier hT) (fun p _ => hfg₀ p)
      u _ (fun i k => ?_) c').trans rfl
    exact congrArg (colourLift (L' (e i)) (d' (e i)) (v' (e i)))
      ((pullback (ZMod 2) (g i) (hL i)).symm_apply_apply k).symm
  have hdeg : D'.surface.degree 2 d' = D.surface.degree 2 fun i => d' (e i) := by
    rw [Surface.degree, Surface.degree, e.sum_comp d', eulerCharacteristic_eq_of_homeomorph
      ((f.toHomeomorph.image D.surface.carrier).trans (Homeomorph.setCongr hG.1))]
  rw [colourEvaluation_apply, key, colourEvaluation_eq D v hu hs,
    colourTransport_symbol hT (stateSum_mem_colourPart D hu)]
  exact of_colourSymbol hdeg _

/-- **The graded lasagna algebra of colourings with two colours.** -/
def gradedColourTheory : Theory.{0} (ZMod 2) 2 where
  space K p := ModuleCat.of (ZMod 2) (ColourClass K p)
  transport g _ K K' hK p := colourTransport hK p
  transport_refl' _ _ hK _ x := colourTransport_refl hK x
  transport_trans' _ _ _ _ _ _ _ _ hK hK' hK'' _ x := colourTransport_trans hK hK' hK'' x
  evaluate D d := colourEvaluation D d
  evaluate_isotopic' := by
    intro ι _ _ L T D D' h d v
    obtain ⟨hb, F, H, hF, hF0, hfix, hc, -⟩ := h
    have e : eulerCharacteristic D.surface.carrier = eulerCharacteristic D'.surface.carrier :=
      eulerCharacteristic_eq_of_homeomorph
        (((F 1).toHomeomorph.image D.surface.carrier).trans (Homeomorph.setCongr hc))
    have hv (u : ∀ i, ColourFunction (L i)) : stateSum D' u = stateSum D u := by
      funext c
      refine (stateSum_congr D D' (F 1) (F 1).continuous (F 1).injective.injOn hc (Equiv.refl ι)
        (fun _ => id) (fun _ => continuous_id) (fun i => Set.mapsTo_id _) (fun i p _ => ?_) id
        continuous_id (Set.image_id _) (fun p _ => (hfix 1 p).1) u _ (fun i k => ?_) c).trans ?_
      · exact ((hfix 1 p).2 i).trans (hb i _ (sphere_subset_closedBall p.2))
      · exact congrArg _ (LocallyConstant.ext fun _ => rfl)
      · exact congrArg _ (LocallyConstant.ext fun _ => rfl)
    change DirectSum.of (ColourClass T) _ (colourEvaluation D' d v) =
      DirectSum.of (ColourClass T) _ (colourEvaluation D d v)
    rw [colourEvaluation_apply, colourEvaluation_apply, hv]
    exact of_colourSymbol (by rw [Surface.degree, Surface.degree, e]) _
  evaluate_natural' D D' f e _ _ hG _ _ hfg₀ _ hT d d' v v' h :=
    (of_colourEvaluation_natural D D' f e hG hfg₀ hT d d' v v' h).trans
      (units_zsmul_eq_self _ _).symm
  evaluate_radial' := by
    intro K D hD p x
    have hp : (D.surface.degree 2 fun _ : Unit => p) = p := by
      simp [Surface.degree, ShiftedTheory.eulerCharacteristic_of_isRadial hD, Prod.mk_zero_zero]
    change DirectSum.of (ColourClass K) _ (colourEvaluation D (fun _ => p) fun _ => x) =
      DirectSum.of (ColourClass K) p x
    rw [colourEvaluation_apply, show stateSum D (fun _ => colourLift K p x) = colourLift K p x from
      funext fun c => stateSum_radial hD _ c]
    exact (of_colourSymbol hp _).trans (congrArg _ (colourSymbol_lift x))
  evaluate_comp' D₁ D₂ D h d₁ d₂ v₁ v₂ := of_colourEvaluation_insertion D₁ D₂ D h d₁ d₂ v₁ v₂

end Lasagna

end
