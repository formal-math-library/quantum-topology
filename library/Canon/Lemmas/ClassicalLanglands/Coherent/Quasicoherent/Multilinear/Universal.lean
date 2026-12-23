import Canon.DerivedGeometry.ComplexMultilinearMap
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.System

/-!
# Universal multilinear maps of complexes of modules

A multilinear map `u` of complexes over `f : Y ⟶ X` is universal if, in every degree, the maps of
modules out of its target are the multilinear families of sections.  As this is asked for every
module, it also holds for families of sections that are given only over an open of `Y`.

## Main definitions and results

* `Scheme.DegreeMultilinearMap`: multilinear families of sections in one degree.
* `Scheme.ComplexMultilinearMap.IsUniversal`.
* `Scheme.ComplexMultilinearMap.IsUniversal.exists_linearOn`, `.linearOn_ext`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme

open Modules

variable {X Y : Scheme.{u}}

/-- A multilinear family of sections of a module `G`, in degree `n`, on homogeneous sections of
complexes, over a morphism of schemes. -/
@[ext]
structure DegreeMultilinearMap (f : Y ⟶ X) {ι : Type} [Fintype ι] [LinearOrder ι]
    (K : ι → CochainComplex X.Modules ℤ) (G : Y.Modules) (n : ℤ) : Type u where
  /-- The value on a family of homogeneous sections. -/
  app (U : X.Opens) (x : ∀ a, GradedSection (K a) U) : Γ(G, f ⁻¹ᵁ U)
  /-- The values are in degree `n`. -/
  app_eq_zero (U : X.Opens) (x : ∀ a, GradedSection (K a) U) (h : ∑ a, (x a).1 ≠ n) : app U x = 0
  /-- The family is additive in each variable. -/
  map_add (U : X.Opens) (x : ∀ a, GradedSection (K a) U) (a : ι) (m : ℤ)
    (v w : Γ((K a).X m, U)) :
    app U (Function.update x a ⟨m, v + w⟩) =
      app U (Function.update x a ⟨m, v⟩) + app U (Function.update x a ⟨m, w⟩)
  /-- The family is linear along `f` in each variable. -/
  map_smul (U : X.Opens) (x : ∀ a, GradedSection (K a) U) (a : ι) (m : ℤ) (r : Γ(X, U))
    (v : Γ((K a).X m, U)) :
    app U (Function.update x a ⟨m, r • v⟩) = f.app U r • app U (Function.update x a ⟨m, v⟩)
  /-- The family commutes with restriction. -/
  naturality {U V : X.Opens} (h : U ≤ V) (x : ∀ a, GradedSection (K a) V) :
    G.res (f.preimage_mono h) (app V x) = app U fun a => (x a).restrict (homOfLE h)

/-- An additive linear map of the sections of a module to those of another over the opens inside
a fixed one, compatible with restriction. -/
@[ext]
structure LinearOn (V : Y.Opens) (M G : Y.Modules) : Type u where
  /-- The map on sections. -/
  app (W : Y.Opens) (h : W ≤ V) : Γ(M, W) →+ Γ(G, W)
  /-- It commutes with restriction. -/
  app_res {W W' : Y.Opens} (h : W ≤ V) (h' : W' ≤ W) (t : Γ(M, W)) :
    app W' (h'.trans h) (M.res h' t) = G.res h' (app W h t)
  /-- It is linear. -/
  app_smul (W : Y.Opens) (h : W ≤ V) (r : Γ(Y, W)) (t : Γ(M, W)) :
    app W h (r • t) = r • app W h t

namespace LinearOn

variable {V : Y.Opens} {M G : Y.Modules}

instance : Add (LinearOn V M G) where
  add a b :=
    { app := fun W h => a.app W h + b.app W h
      app_res := fun h h' t => by
        simp only [AddMonoidHom.add_apply, a.app_res h, b.app_res h]
        exact (map_add (G.presheaf.map (homOfLE h').op).hom _ _).symm
      app_smul := fun W h r t => by
        simp only [AddMonoidHom.add_apply, a.app_smul, b.app_smul, smul_add] }

@[simp]
theorem add_app (a b : LinearOn V M G) (W : Y.Opens) (h : W ≤ V) (t : Γ(M, W)) :
    (a + b).app W h t = a.app W h t + b.app W h t :=
  rfl

/-- The multiple by a function. -/
def smul (r : Γ(Y, V)) (a : LinearOn V M G) : LinearOn V M G where
  app W h := AddMonoidHom.mk' (fun t => Y.presheaf.map (homOfLE h).op r • a.app W h t)
    fun t t' => by simp only [map_add, smul_add]
  app_res {W W'} h h' t := by
    simp only [AddMonoidHom.mk'_apply, a.app_res h]
    rw [Modules.res_smul]
    congr 1
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  app_smul W h s t := by
    simp only [AddMonoidHom.mk'_apply, a.app_smul]
    exact smul_comm _ _ _

@[simp]
theorem smul_app (r : Γ(Y, V)) (a : LinearOn V M G) (W : Y.Opens) (h : W ≤ V) (t : Γ(M, W)) :
    (a.smul r).app W h t = Y.presheaf.map (homOfLE h).op r • a.app W h t :=
  rfl

/-- A map of sections over the opens inside `V` as a map to the extension from `V`. -/
def toHom (a : LinearOn V M G) : M ⟶ extendOpen V G :=
  homOfSections
    (fun W => ((extendEquiv V G W).symm.toAddMonoidHom.comp (a.app (V ⊓ W) inf_le_left)).comp
      (M.presheaf.map (homOfLE (inf_le_right : V ⊓ W ≤ W)).op).hom)
    (fun {W W'} h t => by
      apply (extendEquiv V G W').injective
      simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
        extendEquiv_res, AddEquiv.apply_symm_apply]
      refine Eq.trans ?_ (a.app_res inf_le_left (inf_le_inf_left V h) _)
      exact congrArg (a.app (V ⊓ W') inf_le_left) ((res_res _ _ _).trans (res_res _ _ _).symm))
    fun W r t => by
      apply (extendEquiv V G W).injective
      simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
        extendEquiv_smul, AddEquiv.apply_symm_apply]
      exact (congrArg (a.app (V ⊓ W) inf_le_left) (res_smul _ r t)).trans (a.app_smul _ _ _ _)

@[simp]
theorem extendEquiv_toHom (a : LinearOn V M G) (W : Y.Opens) (t : Γ(M, W)) :
    extendEquiv V G W (a.toHom.app W t) = a.app (V ⊓ W) inf_le_left (M.res inf_le_right t) :=
  (extendEquiv V G W).apply_symm_apply _

/-- The map of sections over the opens inside `V` of a map to the extension from `V`. -/
def ofHom (H : M ⟶ extendOpen V G) : LinearOn V M G where
  app W h := ((G.presheaf.map (homOfLE (le_inf h le_rfl : W ≤ V ⊓ W)).op).hom.comp
    (extendEquiv V G W).toAddMonoidHom).comp (H.app W).hom
  app_res {W W'} h h' t := by
    change G.res _ (extendEquiv V G W' (H.app W' (M.res h' t))) =
      G.res h' (G.res _ (extendEquiv V G W (H.app W t)))
    rw [← res_app, extendEquiv_res, res_res, res_res]
  app_smul W h r t := by
    change G.res _ (extendEquiv V G W (H.app W (r • t))) =
      r • G.res _ (extendEquiv V G W (H.app W t))
    rw [Hom.app_smul, extendEquiv_smul, res_smul]
    congr 1
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact ConcreteCategory.congr_hom (Y.presheaf.map_id (op W)) r

theorem ofHom_app (H : M ⟶ extendOpen V G) (W : Y.Opens) (h : W ≤ V) (t : Γ(M, W)) :
    (ofHom H).app W h t = G.res (le_inf h le_rfl) (extendEquiv V G W (H.app W t)) :=
  rfl

end LinearOn

namespace ComplexMultilinearMap

variable {f : Y ⟶ X} {ι : Type} [Fintype ι] [LinearOrder ι]
  {K : ι → CochainComplex X.Modules ℤ} {T : CochainComplex Y.Modules ℤ}

/-- A multilinear map is *universal* if, in each degree, maps of modules out of its target
correspond to the multilinear families of sections. -/
def IsUniversal (u : ComplexMultilinearMap f K T) : Prop :=
  ∀ (n : ℤ) (G : Y.Modules) (φ : DegreeMultilinearMap f K G n), ∃! H : T.X n ⟶ G,
    ∀ U x, H.app (f ⁻¹ᵁ U) (u.app U x n) = φ.app U x

/-- The multilinear family of a map out of the target in one degree. -/
def degreeMap (u : ComplexMultilinearMap f K T) {n : ℤ} {G : Y.Modules} (H : T.X n ⟶ G) :
    DegreeMultilinearMap f K G n where
  app U x := H.app (f ⁻¹ᵁ U) (u.app U x n)
  app_eq_zero U x h := by rw [u.app_eq_zero U x n h, map_zero]
  map_add U x a m v w := by rw [u.map_add U x a m v w n, _root_.map_add]
  map_smul U x a m r v := by rw [u.map_smul U x a m r v n, Hom.app_smul]
  naturality {U V} h x := by
    rw [res_app]
    exact congrArg _ (u.naturality (homOfLE h) x n)

namespace IsUniversal

variable {u : ComplexMultilinearMap f K T} (hu : u.IsUniversal)
include hu

/-- Maps out of the target of a universal map agree if they do on its values. -/
theorem hom_ext {n : ℤ} {G : Y.Modules} {H H' : T.X n ⟶ G}
    (h : ∀ U x, ∑ a, (x a).1 = n → H.app (f ⁻¹ᵁ U) (u.app U x n) = H'.app (f ⁻¹ᵁ U) (u.app U x n)) :
    H = H' := by
  refine (hu n G (u.degreeMap H')).unique (fun U x => ?_) fun U x => rfl
  by_cases hx : ∑ a, (x a).1 = n
  · exact h U x hx
  · change H.app _ _ = H'.app _ _
    rw [u.app_eq_zero U x n hx, map_zero, map_zero]

/-- Linear maps on the sections inside an open agree if they do on the values of a universal
map. -/
theorem linearOn_ext {V : Y.Opens} {n : ℤ} {G : Y.Modules} {a b : LinearOn V (T.X n) G}
    (h : ∀ (U : X.Opens) (W : Y.Opens) (hV : W ≤ V) (hU : W ≤ f ⁻¹ᵁ U)
      (x : ∀ a, GradedSection (K a) U), ∑ a, (x a).1 = n →
        a.app W hV ((T.X n).res hU (u.app U x n)) = b.app W hV ((T.X n).res hU (u.app U x n)))
    (W : Y.Opens) (hW : W ≤ V) (t : Γ(T.X n, W)) : a.app W hW t = b.app W hW t := by
  have e : a.toHom = b.toHom := hu.hom_ext fun U x hx => by
    apply (extendEquiv V G _).injective
    rw [LinearOn.extendEquiv_toHom, LinearOn.extendEquiv_toHom]
    exact h U _ inf_le_left inf_le_right x hx
  have key := congrArg (fun H => G.res (le_inf hW le_rfl : W ≤ V ⊓ W)
    (extendEquiv V G W (H.app W t))) e
  simp only [LinearOn.extendEquiv_toHom, ← LinearOn.app_res, res_res, res_self] at key
  exact key

/-- A multilinear family of sections given inside an open extends uniquely along a universal
map. -/
theorem exists_linearOn {V : Y.Opens} {n : ℤ} {G : Y.Modules}
    (Φ : ∀ (U : X.Opens) (W : Y.Opens), W ≤ V → W ≤ f ⁻¹ᵁ U →
      (∀ a, GradedSection (K a) U) → Γ(G, W))
    (hres : ∀ U W W' (hV : W ≤ V) (hU : W ≤ f ⁻¹ᵁ U) (h : W' ≤ W) x, ∑ a, (x a).1 = n →
      G.res h (Φ U W hV hU x) = Φ U W' (h.trans hV) (h.trans hU) x)
    (hrestrict : ∀ U U' W (hV : W ≤ V) (h : U' ≤ U) (hU : W ≤ f ⁻¹ᵁ U') x, ∑ a, (x a).1 = n →
      Φ U' W hV hU (fun a => (x a).restrict (homOfLE h)) =
        Φ U W hV (hU.trans (f.preimage_mono h)) x)
    (hadd : ∀ U W (hV : W ≤ V) (hU : W ≤ f ⁻¹ᵁ U) (x : ∀ a, GradedSection (K a) U) a m v w,
      ∑ b, (Function.update x a (⟨m, v + w⟩ : GradedSection (K a) U) b).1 = n →
        Φ U W hV hU (Function.update x a ⟨m, v + w⟩) =
          Φ U W hV hU (Function.update x a ⟨m, v⟩) + Φ U W hV hU (Function.update x a ⟨m, w⟩))
    (hsmul : ∀ U W (hV : W ≤ V) (hU : W ≤ f ⁻¹ᵁ U) (x : ∀ a, GradedSection (K a) U) a m
      (r : Γ(X, U)) v, ∑ b, (Function.update x a (⟨m, r • v⟩ : GradedSection (K a) U) b).1 = n →
        Φ U W hV hU (Function.update x a ⟨m, r • v⟩) =
          f.appLE U W hU r • Φ U W hV hU (Function.update x a ⟨m, v⟩)) :
    ∃ b : LinearOn V (T.X n) G, ∀ U W (hV : W ≤ V) (hU : W ≤ f ⁻¹ᵁ U) x, ∑ a, (x a).1 = n →
      b.app W hV ((T.X n).res hU (u.app U x n)) = Φ U W hV hU x := by
  have hdeg : ∀ {U : X.Opens} (x : ∀ a, GradedSection (K a) U) a m (v v' : Γ((K a).X m, U)),
      ∑ b, (Function.update x a (⟨m, v⟩ : GradedSection (K a) U) b).1 =
        ∑ b, (Function.update x a (⟨m, v'⟩ : GradedSection (K a) U) b).1 := fun x a m v v' =>
    Finset.sum_congr rfl fun b _ => by
      rcases eq_or_ne b a with rfl | hb
      · simp
      · simp [Function.update_of_ne hb]
  let φ : DegreeMultilinearMap f K (extendOpen V G) n :=
    { app := fun U x => if ∑ a, (x a).1 = n then
        (extendEquiv V G (f ⁻¹ᵁ U)).symm (Φ U (V ⊓ f ⁻¹ᵁ U) inf_le_left inf_le_right x) else 0
      app_eq_zero := fun U x h => if_neg h
      map_add := fun U x a m v w => by
        simp only [hdeg x a m v (v + w), hdeg x a m w (v + w)]
        split_ifs with h
        · rw [hadd _ _ _ _ _ _ _ _ _ h, _root_.map_add]
        · rw [add_zero]
      map_smul := fun U x a m r v => by
        simp only [hdeg x a m v (r • v)]
        split_ifs with h
        · apply (extendEquiv V G _).injective
          rw [extendEquiv_smul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
            hsmul _ _ _ _ _ _ _ _ _ h]
          rfl
        · rw [smul_zero]
      naturality := fun {U U'} h x => by
        change _ = if ∑ a, (x a).1 = n then _ else _
        split_ifs with hx
        · apply (extendEquiv V G _).injective
          rw [extendEquiv_res, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
            hres _ _ _ _ _ _ _ hx, hrestrict _ _ _ _ h _ _ hx]
        · exact map_zero _ }
  obtain ⟨H, hH, -⟩ := hu n _ φ
  refine ⟨LinearOn.ofHom H, fun U W hV hU x hx => ?_⟩
  rw [LinearOn.ofHom_app, ← res_app, extendEquiv_res, hH,
    show φ.app U x = _ from if_pos hx, AddEquiv.apply_symm_apply, res_res, hres _ _ _ _ _ _ _ hx]

end IsUniversal

end ComplexMultilinearMap

end AlgebraicGeometry.Scheme
