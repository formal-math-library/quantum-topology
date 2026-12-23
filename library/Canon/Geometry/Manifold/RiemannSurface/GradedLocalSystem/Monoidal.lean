import Canon.Geometry.Manifold.RiemannSurface.OpenClosed
import Canon.Lemmas.Topology.Sheaves.Frame
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# The product of spaces with graded local systems

The product of `(X, E)` and `(Y, F)` is `X × Y` with, in degree `d`, the sheaf of families in the
spaces `⊕_{i + j = d} E^i_x ⊗ F^j_y` that near each point are finite sums of tensor products of
sections over a box `U × U'`. It is locally constant, with these spaces as its stalks, and it
makes the spaces with graded local systems a symmetric monoidal category whose symmetry carries
the Koszul sign.
-/

open TopologicalSpace Opposite CategoryTheory
open scoped DirectSum TensorProduct Topology

noncomputable section

universe u

namespace GradedSpaceWithLocalSystem

variable {K : Type u} [Field K] (A B : GradedSpaceWithLocalSystem K)

/-- The ways of writing the degree `d` as `i + j`. -/
abbrev Deg (d : ℤ) : Type :=
  {ij : ℤ × ℤ // ij.1 + ij.2 = d}

/-- The stalk of `E^d` at `x`. -/
abbrev degreeStalk (d : ℤ) (x : A.space) : Type u :=
  (A.system d).sheaf.presheaf.stalk x

/-- The sections of `E^d` over `U`. -/
abbrev degreeSections (d : ℤ) (U : Opens A.space) : Type u :=
  (A.system d).sheaf.presheaf.obj (op U)

/-- The degree `d` part of `E_x ⊗ F_y`, graded by `i + j = d`. -/
abbrev tensorFiber (d : ℤ) (p : A.space × B.space) : Type u :=
  ⨁ ij : Deg d, A.degreeStalk ij.1.1 p.1 ⊗[K] B.degreeStalk ij.1.2 p.2

/-- Formal tensor products of sections over the box `U × U'`, of total degree `d`. -/
abbrev boxSections (d : ℤ) (U : Opens A.space) (U' : Opens B.space) : Type u :=
  ⨁ ij : Deg d, A.degreeSections ij.1.1 U ⊗[K] B.degreeSections ij.1.2 U'

/-- The value at a point of the box of a tensor product of sections: the tensor product of
their germs. -/
def boxGerm (d : ℤ) (U : Opens A.space) (U' : Opens B.space) (q : A.space × B.space)
    (h : q.1 ∈ U) (h' : q.2 ∈ U') : boxSections A B d U U' →ₗ[K] tensorFiber A B d q :=
  DirectSum.toModule K _ _ fun ij =>
    DirectSum.lof K (Deg d) (fun ij => A.degreeStalk ij.1.1 q.1 ⊗[K] B.degreeStalk ij.1.2 q.2) ij ∘ₗ
      TensorProduct.map ((A.system ij.1.1).sheaf.presheaf.germ U q.1 h).hom
        ((B.system ij.1.2).sheaf.presheaf.germ U' q.2 h').hom

/-- Restriction of tensor products of sections to a smaller box. -/
def boxRes (d : ℤ) {U V : Opens A.space} {U' V' : Opens B.space} (hU : V ≤ U) (hU' : V' ≤ U') :
    boxSections A B d U U' →ₗ[K] boxSections A B d V V' :=
  DirectSum.toModule K _ _ fun ij =>
    DirectSum.lof K (Deg d) (fun ij => A.degreeSections ij.1.1 V ⊗[K] B.degreeSections ij.1.2 V')
      ij ∘ₗ TensorProduct.map ((A.system ij.1.1).sheaf.presheaf.map (homOfLE hU).op).hom
        ((B.system ij.1.2).sheaf.presheaf.map (homOfLE hU').op).hom

/-- Restriction does not change values. -/
theorem boxGerm_boxRes (d : ℤ) {U V : Opens A.space} {U' V' : Opens B.space} (hU : V ≤ U)
    (hU' : V' ≤ U') (q : A.space × B.space) (h : q.1 ∈ V) (h' : q.2 ∈ V')
    (t : boxSections A B d U U') :
    boxGerm A B d V V' q h h' (boxRes A B d hU hU' t) =
      boxGerm A B d U U' q (hU h) (hU' h') t := by
  refine LinearMap.congr_fun (f := boxGerm A B d V V' q h h' ∘ₗ boxRes A B d hU hU')
    (DirectSum.linearMap_ext K fun ij => TensorProduct.ext' fun u v => ?_) t
  simp only [boxGerm, boxRes, LinearMap.comp_apply, DirectSum.toModule_lof,
    TensorProduct.map_tmul]
  exact congrArg _ (congrArg₂ (fun a b => a ⊗ₜ[K] b)
    ((A.system ij.1.1).sheaf.presheaf.germ_res_apply (homOfLE hU) q.1 h u)
    ((B.system ij.1.2).sheaf.presheaf.germ_res_apply (homOfLE hU') q.2 h' v))

/-- The box `U × U'`. -/
def box (U : Opens A.space) (U' : Opens B.space) : Opens (TopCat.of (A.space × B.space)) :=
  ⟨(U : Set A.space) ×ˢ (U' : Set B.space), U.isOpen.prod U'.isOpen⟩

/-- The families over `W` that near each point are values of a tensor product of sections. -/
def tensorSections (d : ℤ) (W : Opens (TopCat.of (A.space × B.space))) :
    Submodule K (∀ q : W, tensorFiber A B d q.1) where
  carrier := {s | ∀ q : W, ∃ (U : Opens A.space) (U' : Opens B.space), q.1.1 ∈ U ∧ q.1.2 ∈ U' ∧
    ∃ t : boxSections A B d U U', ∀ (r : W) (h : r.1.1 ∈ U) (h' : r.1.2 ∈ U'),
      s r = boxGerm A B d U U' r.1 h h' t}
  zero_mem' q := ⟨⊤, ⊤, trivial, trivial, 0, fun r h h' => (map_zero _).symm⟩
  add_mem' := by
    intro s s' hs hs' q
    obtain ⟨U, U', hq, hq', t, ht⟩ := hs q
    obtain ⟨V, V', hv, hv', t', ht'⟩ := hs' q
    refine ⟨U ⊓ V, U' ⊓ V', ⟨hq, hv⟩, ⟨hq', hv'⟩,
      boxRes A B d inf_le_left inf_le_left t + boxRes A B d inf_le_right inf_le_right t',
      fun r h h' => ?_⟩
    rw [map_add, boxGerm_boxRes, boxGerm_boxRes, ← ht, ← ht']
    rfl
  smul_mem' := by
    intro c s hs q
    obtain ⟨U, U', hq, hq', t, ht⟩ := hs q
    exact ⟨U, U', hq, hq', c • t, fun r h h' =>
      (congrArg (c • ·) (ht r h h')).trans (map_smul _ c t).symm⟩

/-- The presheaf `π₁*E ⊗ π₂*F` in degree `d`. -/
def tensorPresheaf (d : ℤ) :
    (TopCat.of (A.space × B.space)).Presheaf (ModuleCat.{u} K) where
  obj W := ModuleCat.of K (tensorSections A B d W.unop)
  map {W W'} i := ModuleCat.ofHom
    { toFun := fun s => ⟨fun q => s.1 ⟨q.1, i.unop.le q.2⟩, fun q => by
        obtain ⟨U, U', hq, hq', t, ht⟩ := s.2 ⟨q.1, i.unop.le q.2⟩
        exact ⟨U, U', hq, hq', t, fun r h h' => ht ⟨r.1, i.unop.le r.2⟩ h h'⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The families that are locally tensor products of sections form a sheaf. -/
theorem isSheaf_tensorPresheaf (d : ℤ) : (tensorPresheaf A B d).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  have key : ∀ (i j : ι) (q : TopCat.of (A.space × B.space)) (hi : q ∈ U i) (hj : q ∈ U j),
      (sf i).1 ⟨q, hi⟩ = (sf j).1 ⟨q, hj⟩ := fun i j q hi hj =>
    congrArg (fun s : tensorSections A B d (U i ⊓ U j) => s.1 ⟨q, hi, hj⟩) (hsf i j)
  have hmem : ∀ q : (iSup U : Opens _), ∃ i, q.1 ∈ U i := fun q => Opens.mem_iSup.1 q.2
  choose idx hidx using hmem
  let g : ∀ q : (iSup U : Opens _), tensorFiber A B d q.1 := fun q =>
    (sf (idx q)).1 ⟨q.1, hidx q⟩
  have hg : g ∈ tensorSections A B d (iSup U) := fun q => by
    obtain ⟨V, V', hq, hq', t, ht⟩ := (sf (idx q)).2 ⟨q.1, hidx q⟩
    obtain ⟨_, ⟨N, hN, N', hN', rfl⟩, hqN, hsub⟩ :=
      (isTopologicalBasis_opens.prod isTopologicalBasis_opens).exists_subset_of_mem_open
        (hidx q) (U (idx q)).isOpen
    refine ⟨V ⊓ ⟨N, hN⟩, V' ⊓ ⟨N', hN'⟩, ⟨hq, hqN.1⟩, ⟨hq', hqN.2⟩,
      boxRes A B d inf_le_left inf_le_left t, fun r h h' => ?_⟩
    rw [boxGerm_boxRes]
    exact (key _ _ r.1 (hidx r) (hsub ⟨h.2, h'.2⟩)).trans (ht ⟨r.1, hsub ⟨h.2, h'.2⟩⟩ h.1 h'.1)
  refine ⟨⟨g, hg⟩, fun i => Subtype.ext (funext fun q => key _ _ q.1 _ q.2), fun s hs => ?_⟩
  exact Subtype.ext (funext fun q => (congrArg
    (fun s' : tensorSections A B d (U (idx q)) => s'.1 ⟨q.1, hidx q⟩) (hs (idx q))))

/-- The sheaf `π₁*E ⊗ π₂*F` in degree `d`. -/
def tensorSheaf (d : ℤ) : (TopCat.of (A.space × B.space)).Sheaf (ModuleCat.{u} K) :=
  ⟨tensorPresheaf A B d, isSheaf_tensorPresheaf A B d⟩

/-- The value at `p` of a family over a neighbourhood of `p`. -/
def valueAt (d : ℤ) (W : Opens (TopCat.of (A.space × B.space)))
    (p : TopCat.of (A.space × B.space)) (hp : p ∈ W) :
    (tensorPresheaf A B d).obj (op W) ⟶ ModuleCat.of K (tensorFiber A B d p) :=
  ModuleCat.ofHom (X := tensorSections A B d W)
    { toFun := fun s => s.1 ⟨p, hp⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Restriction does not change the value at a point. -/
theorem map_valueAt (d : ℤ) {W W' : Opens (TopCat.of (A.space × B.space))} (i : W ⟶ W')
    (p : TopCat.of (A.space × B.space)) (hp : p ∈ W) :
    (tensorPresheaf A B d).map i.op ≫ valueAt A B d W p hp =
      valueAt A B d W' p (i.le hp) := by
  rfl

/-- Evaluation of a germ of `π₁*E ⊗ π₂*F` at its point. -/
def tensorEval (d : ℤ) (p : TopCat.of (A.space × B.space)) :
    (tensorSheaf A B d).presheaf.stalk p ⟶ ModuleCat.of K (tensorFiber A B d p) :=
  Limits.colimit.desc ((OpenNhds.inclusion p).op ⋙ tensorPresheaf A B d)
    { pt := ModuleCat.of K (tensorFiber A B d p)
      ι :=
        { app := fun N => valueAt A B d N.unop.1 p N.unop.2
          naturality := fun _ N' i =>
            (map_valueAt A B d ((OpenNhds.inclusion p).map i.unop) p N'.unop.2).trans
              (Category.comp_id _).symm } }

/-- Evaluation of the germ of a family is its value. -/
theorem tensorEval_germ (d : ℤ) (W : Opens (TopCat.of (A.space × B.space)))
    (p : TopCat.of (A.space × B.space)) (hp : p ∈ W) (s : tensorSections A B d W) :
    (tensorEval A B d p).hom (((tensorSheaf A B d).presheaf.germ W p hp).hom s) = s.1 ⟨p, hp⟩ :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (Limits.colimit.ι_desc (F := (OpenNhds.inclusion p).op ⋙ tensorPresheaf A B d) _
      (op (⟨W, hp⟩ : OpenNhds p)))) s

/-- A tensor product of sections over a box, as a family on the box. -/
def boxFamily (d : ℤ) (U : Opens A.space) (U' : Opens B.space) :
    boxSections A B d U U' →ₗ[K] tensorSections A B d (box A B U U') :=
  LinearMap.codRestrict _ (LinearMap.pi fun q => boxGerm A B d U U' q.1 q.2.1 q.2.2)
    fun t q => ⟨U, U', q.2.1, q.2.2, t, fun _ _ _ => rfl⟩

section Frames

variable {A B} {U : Opens A.space} {U' : Opens B.space}
  (φ : ∀ i, TopCat.Sheaf.Frame (A.system i).sheaf U)
  (ψ : ∀ j, TopCat.Sheaf.Frame (B.system j).sheaf U')

/-- Coefficients in frames of `E` and `F`, of total degree `d`. -/
abbrev frameCoeff (d : ℤ) : Type u :=
  ⨁ ij : Deg d, (φ ij.1.1).fiber ⊗[K] (ψ ij.1.2).fiber

/-- The tensor product of sections with given coefficients in the frames. -/
def frameBox (d : ℤ) : frameCoeff φ ψ d →ₗ[K] boxSections A B d U U' :=
  DirectSum.toModule K _ _ fun ij =>
    DirectSum.lof K (Deg d) (fun ij => A.degreeSections ij.1.1 U ⊗[K] B.degreeSections ij.1.2 U')
      ij ∘ₗ TensorProduct.map (φ ij.1.1).sec.hom (ψ ij.1.2).sec.hom

/-- At every point of the box the values of the frames form a basis of coefficients. -/
theorem bijective_boxGerm_frameBox (d : ℤ) (q : A.space × B.space) (h : q.1 ∈ U)
    (h' : q.2 ∈ U') : Function.Bijective (boxGerm A B d U U' q h h' ∘ₗ frameBox φ ψ d) := by
  let e : frameCoeff φ ψ d ≃ₗ[K] tensorFiber A B d q :=
    DFinsupp.mapRange.linearEquiv fun ij : Deg d =>
      TensorProduct.congr ((φ ij.1.1).equiv q.1 h) ((ψ ij.1.2).equiv q.2 h')
  have he : boxGerm A B d U U' q h h' ∘ₗ frameBox φ ψ d = e.toLinearMap := by
    refine DirectSum.linearMap_ext K fun ij => TensorProduct.ext' fun a b => ?_
    simp only [boxGerm, frameBox, LinearMap.comp_apply, DirectSum.toModule_lof,
      TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap]
    exact (DFinsupp.mapRange_single (f := fun ij : Deg d => ⇑(TensorProduct.congr
      ((φ ij.1.1).equiv q.1 h) ((ψ ij.1.2).equiv q.2 h'))) (hf := fun _ => map_zero _)
      (i := ij) (b := a ⊗ₜ[K] b)).symm
  rw [he]
  exact e.bijective

/-- Near each point of the box a tensor product of sections has constant coefficients. -/
theorem exists_frameCoeff (d : ℤ) {V : Opens A.space} {V' : Opens B.space}
    (t : boxSections A B d V V') (q : A.space × B.space) (hqU : q.1 ∈ U) (hqU' : q.2 ∈ U')
    (hqV : q.1 ∈ V) (hqV' : q.2 ∈ V') :
    ∃ N ∈ 𝓝 q, ∃ c : frameCoeff φ ψ d, ∀ r ∈ N, ∃ (h₁ : r.1 ∈ U) (h₂ : r.2 ∈ U')
      (g₁ : r.1 ∈ V) (g₂ : r.2 ∈ V'),
      boxGerm A B d V V' r g₁ g₂ t = boxGerm A B d U U' r h₁ h₂ (frameBox φ ψ d c) := by
  have hbox : ((U ⊓ V : Opens A.space) : Set A.space) ×ˢ ((U' ⊓ V' : Opens B.space) : Set B.space)
      ∈ 𝓝 q :=
    ((U ⊓ V).isOpen.prod (U' ⊓ V').isOpen).mem_nhds ⟨⟨hqU, hqV⟩, hqU', hqV'⟩
  induction t using DirectSum.induction_on with
  | zero => exact ⟨_, hbox, 0, fun r hr => ⟨hr.1.1, hr.2.1, hr.1.2, hr.2.2, by simp⟩⟩
  | of ij x =>
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨_, hbox, 0, fun r hr => ⟨hr.1.1, hr.2.1, hr.1.2, hr.2.2, by simp⟩⟩
    | tmul u v =>
      obtain ⟨N, hNV, hNU, hqN, a, ha⟩ := (φ ij.1.1).exists_germ_eq_sec u q.1 hqV hqU
      obtain ⟨N', hN'V, hN'U, hqN', b, hb⟩ := (ψ ij.1.2).exists_germ_eq_sec v q.2 hqV' hqU'
      refine ⟨(N : Set A.space) ×ˢ (N' : Set B.space),
        (N.isOpen.prod N'.isOpen).mem_nhds ⟨hqN, hqN'⟩,
        DirectSum.lof K (Deg d) (fun ij => (φ ij.1.1).fiber ⊗[K] (ψ ij.1.2).fiber) ij (a ⊗ₜ b),
        fun r hr => ⟨hNU hr.1, hN'U hr.2, hNV hr.1, hN'V hr.2, ?_⟩⟩
      rw [← DirectSum.lof_eq_of K]
      simp only [boxGerm, frameBox, DirectSum.toModule_lof, LinearMap.comp_apply,
        TensorProduct.map_tmul]
      exact congrArg _ (congrArg₂ (fun a b => a ⊗ₜ[K] b) (ha r.1 hr.1) (hb r.2 hr.2))
    | add x y hx hy =>
      obtain ⟨N, hN, c, hc⟩ := hx
      obtain ⟨N', hN', c', hc'⟩ := hy
      refine ⟨N ∩ N', Filter.inter_mem hN hN', c + c', fun r hr => ?_⟩
      obtain ⟨h₁, h₂, g₁, g₂, e⟩ := hc r hr.1
      obtain ⟨_, _, _, _, e'⟩ := hc' r hr.2
      exact ⟨h₁, h₂, g₁, g₂, by rw [map_add, map_add, map_add, map_add, e, e']⟩
  | add x y hx hy =>
    obtain ⟨N, hN, c, hc⟩ := hx
    obtain ⟨N', hN', c', hc'⟩ := hy
    refine ⟨N ∩ N', Filter.inter_mem hN hN', c + c', fun r hr => ?_⟩
    obtain ⟨h₁, h₂, g₁, g₂, e⟩ := hc r hr.1
    obtain ⟨_, _, _, _, e'⟩ := hc' r hr.2
    exact ⟨h₁, h₂, g₁, g₂, by rw [map_add, map_add, map_add, e, e']⟩

end Frames

/-- Two systems have frames in all degrees on boxes around every point. -/
theorem exists_frames (p : A.space × B.space) :
    ∃ (U : Opens A.space) (U' : Opens B.space), p.1 ∈ U ∧ p.2 ∈ U' ∧
      Nonempty (∀ i, TopCat.Sheaf.Frame (A.system i).sheaf U) ∧
      Nonempty (∀ j, TopCat.Sheaf.Frame (B.system j).sheaf U') := by
  obtain ⟨U, hU, h⟩ := A.exists_isConstant p.1
  obtain ⟨U', hU', h'⟩ := B.exists_isConstant p.2
  exact ⟨U, U', hU, hU',
    ⟨fun i => (TopCat.Sheaf.nonempty_frame_of_isConstant _ U (h i)).some⟩,
    ⟨fun j => (TopCat.Sheaf.nonempty_frame_of_isConstant _ U' (h' j)).some⟩⟩

/-- A germ of `π₁*E ⊗ π₂*F` is its value: the stalk is `⊕_{i + j = d} E^i_x ⊗ F^j_y`. -/
theorem bijective_tensorEval (d : ℤ) (p : TopCat.of (A.space × B.space)) :
    Function.Bijective (tensorEval A B d p).hom := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨W, hp, s, rfl⟩ := (tensorSheaf A B d).presheaf.exists_germ_eq a
    let s' : tensorSections A B d W := s
    obtain ⟨V, V', hv, hv', t, ht⟩ := s'.2 ⟨p, hp⟩
    obtain ⟨U, U', hu, hu', ⟨φ⟩, ⟨ψ⟩⟩ := exists_frames A B p
    obtain ⟨N, hN, c, hc⟩ := exists_frameCoeff φ ψ d t p hu hu' hv hv'
    rw [show ((tensorSheaf A B d).presheaf.germ W p hp) s =
      ((tensorSheaf A B d).presheaf.germ W p hp).hom s' from rfl, tensorEval_germ] at ha
    obtain ⟨h₁, h₂, g₁, g₂, e⟩ := hc p (mem_of_mem_nhds hN)
    have hc0 : c = 0 := (bijective_boxGerm_frameBox φ ψ d p h₁ h₂).1 (by
      rw [map_zero]
      exact e.symm.trans ((ht ⟨p, hp⟩ g₁ g₂).symm.trans ha))
    obtain ⟨O, hON, hO, hpO⟩ := mem_nhds_iff.1 (Filter.inter_mem hN (W.isOpen.mem_nhds hp))
    let O' : Opens (TopCat.of (A.space × B.space)) := ⟨O, hO⟩
    have hOW : O' ≤ W := fun r hr => (hON hr).2
    rw [← (tensorSheaf A B d).presheaf.germ_res_apply (homOfLE hOW) p hpO s]
    refine (congrArg _ (Subtype.ext (funext fun r => ?_) :
      ((tensorSheaf A B d).presheaf.map (homOfLE hOW).op).hom s =
        (0 : tensorSections A B d O'))).trans (map_zero _)
    obtain ⟨k₁, k₂, l₁, l₂, e'⟩ := hc r.1 (hON r.2).1
    refine (ht ⟨r.1, hOW r.2⟩ l₁ l₂).trans (e'.trans ?_)
    rw [hc0, map_zero, map_zero]
    rfl
  · intro z
    obtain ⟨U, U', hu, hu', ⟨φ⟩, ⟨ψ⟩⟩ := exists_frames A B p
    obtain ⟨c, hc⟩ := (bijective_boxGerm_frameBox φ ψ d p hu hu').2 z
    exact ⟨((tensorSheaf A B d).presheaf.germ (box A B U U') p ⟨hu, hu'⟩).hom
      (boxFamily A B d U U' (frameBox φ ψ d c)), (tensorEval_germ A B d _ _ _ _).trans hc⟩

/-- The stalk of `π₁*E ⊗ π₂*F` at `(x, y)` is `⊕_{i + j = d} E^i_x ⊗ F^j_y`. -/
def tensorEquiv (d : ℤ) (p : TopCat.of (A.space × B.space)) :
    (tensorSheaf A B d).presheaf.stalk p ≃ₗ[K] tensorFiber A B d p :=
  LinearEquiv.ofBijective (tensorEval A B d p).hom (bijective_tensorEval A B d p)

/-- Frames of the factors give a frame of the product. -/
def tensorFrame {U : Opens A.space} {U' : Opens B.space}
    (φ : ∀ i, TopCat.Sheaf.Frame (A.system i).sheaf U)
    (ψ : ∀ j, TopCat.Sheaf.Frame (B.system j).sheaf U') (d : ℤ) :
    TopCat.Sheaf.Frame (tensorSheaf A B d) (box A B U U') where
  fiber := ModuleCat.of K (frameCoeff φ ψ d)
  sec := ModuleCat.ofHom (boxFamily A B d U U' ∘ₗ frameBox φ ψ d)
  isIso_germ p hp := by
    rw [ConcreteCategory.isIso_iff_bijective]
    have h := bijective_boxGerm_frameBox φ ψ d p hp.1 hp.2
    refine ((tensorEquiv A B d p).bijective.of_comp_iff' _).1 ?_
    convert h using 1
    funext c
    exact tensorEval_germ A B d _ _ _ _

/-- The product `(X, E) ⊗ (Y, F) = (X × Y, π₁*E ⊗ π₂*F)`, with the graded tensor product on
stalks.

See more: costello-tcft-calabi-yau p.19
Convention: `π₁*E ⊗ π₂*F` is given by its sections, the families in `⊕_{i + j = d} E^i_x ⊗ F^j_y` that near each point are finite sums of tensor products of sections of the factors over a box. -/
abbrev tensor : GradedSpaceWithLocalSystem K where
  space := TopCat.of (A.space × B.space)
  system d :=
    { sheaf := tensorSheaf A B d
      isLocallyConstant := fun p => by
        obtain ⟨U, U', hu, hu', ⟨φ⟩, ⟨ψ⟩⟩ := exists_frames A B p
        exact ⟨box A B U U', ⟨hu, hu'⟩,
          TopCat.Sheaf.isConstant_of_frame (tensorFrame A B φ ψ d)⟩ }
  exists_isConstant p := by
    obtain ⟨U, U', hu, hu', ⟨φ⟩, ⟨ψ⟩⟩ := exists_frames A B p
    exact ⟨box A B U U', ⟨hu, hu'⟩,
      fun d => TopCat.Sheaf.isConstant_of_frame (tensorFrame A B φ ψ d)⟩

/-- The tensor product `a ⊗ b` of germs, as a germ of the product. -/
def tensorGerm {d : ℤ} (ij : Deg d) (p : (tensor A B).space) :
    A.degreeStalk ij.1.1 p.1 →ₗ[K] B.degreeStalk ij.1.2 p.2 →ₗ[K] (tensor A B).degreeStalk d p :=
  (TensorProduct.mk K _ _).compr₂ ((tensorEquiv A B d p).symm.toLinearMap ∘ₗ
    DirectSum.lof K (Deg d) (fun ij => A.degreeStalk ij.1.1 p.1 ⊗[K] B.degreeStalk ij.1.2 p.2) ij)

/-- The tensor product `u ⊗ v` of sections, as a section over the box. -/
def boxSection {d : ℤ} (ij : Deg d) {U : Opens A.space} {U' : Opens B.space}
    (u : A.degreeSections ij.1.1 U) (v : B.degreeSections ij.1.2 U') :
    (tensor A B).degreeSections d (box A B U U') :=
  boxFamily A B d U U' (DirectSum.lof K (Deg d)
    (fun ij => A.degreeSections ij.1.1 U ⊗[K] B.degreeSections ij.1.2 U') ij (u ⊗ₜ v))

/-- The germs of `u ⊗ v` are the tensor products of the germs. -/
theorem germ_boxSection {d : ℤ} (ij : Deg d) {U : Opens A.space} {U' : Opens B.space}
    (u : A.degreeSections ij.1.1 U) (v : B.degreeSections ij.1.2 U')
    (q : (tensor A B).space) (h : q.1 ∈ U) (h' : q.2 ∈ U') :
    (((tensor A B).system d).sheaf.presheaf.germ (box A B U U') q ⟨h, h'⟩).hom
        (boxSection A B ij u v) =
      tensorGerm A B ij q (((A.system ij.1.1).sheaf.presheaf.germ U q.1 h).hom u)
        (((B.system ij.1.2).sheaf.presheaf.germ U' q.2 h').hom v) := by
  refine (LinearEquiv.eq_symm_apply (tensorEquiv A B d q)).2 ?_
  refine (tensorEval_germ A B d (box A B U U') q (show q ∈ box A B U U' from ⟨h, h'⟩)
    (boxSection A B ij u v)).trans ?_
  change boxGerm A B d U U' q h h' (DirectSum.lof K (Deg d)
    (fun ij => A.degreeSections ij.1.1 U ⊗[K] B.degreeSections ij.1.2 U') ij (u ⊗ₜ[K] v)) = _
  simp [boxGerm]

variable {A B}

/-- A linear map out of a stalk of the product, given on tensor products of germs. -/
def tensorLift {d : ℤ} (p : (tensor A B).space) {M : Type u} [AddCommGroup M] [Module K M]
    (L : ∀ ij : Deg d, A.degreeStalk ij.1.1 p.1 →ₗ[K] B.degreeStalk ij.1.2 p.2 →ₗ[K] M) :
    (tensor A B).degreeStalk d p →ₗ[K] M :=
  DirectSum.toModule K _ _ (fun ij => TensorProduct.lift (L ij)) ∘ₗ
    (tensorEquiv A B d p).toLinearMap

/-- `tensorLift L` takes the value `L a b` on `a ⊗ b`. -/
theorem tensorLift_tensorGerm {d : ℤ} (p : (tensor A B).space) {M : Type u} [AddCommGroup M]
    [Module K M] (L : ∀ ij : Deg d, A.degreeStalk ij.1.1 p.1 →ₗ[K] B.degreeStalk ij.1.2 p.2 →ₗ[K] M)
    (ij : Deg d) (a : A.degreeStalk ij.1.1 p.1) (b : B.degreeStalk ij.1.2 p.2) :
    tensorLift p L (tensorGerm A B ij p a b) = L ij a b := by
  change DirectSum.toModule K _ _ _ (tensorEquiv A B d p ((tensorEquiv A B d p).symm _)) = _
  rw [LinearEquiv.apply_symm_apply, DirectSum.toModule_lof]
  rfl

/-- The tensor products of germs span a stalk of the product. -/
theorem mem_of_tensorGerm_mem {d : ℤ} {p : (tensor A B).space}
    (S : Submodule K ((tensor A B).degreeStalk d p))
    (h : ∀ (ij : Deg d) a b, tensorGerm A B ij p a b ∈ S) (z : (tensor A B).degreeStalk d p) :
    z ∈ S := by
  let g : tensorFiber A B d p →ₗ[K] (tensor A B).degreeStalk d p :=
    (tensorEquiv A B d p).symm.toLinearMap
  have hS : ∀ w, g w ∈ S := by
    intro w
    induction w using DirectSum.induction_on with
    | zero => rw [map_zero]; exact S.zero_mem
    | of ij x =>
      rw [← DirectSum.lof_eq_of K]
      induction x using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]; exact S.zero_mem
      | tmul a b => exact h ij a b
      | add x y hx hy => rw [map_add, map_add]; exact S.add_mem hx hy
    | add x y hx hy => rw [map_add]; exact S.add_mem hx hy
  exact (tensorEquiv A B d p).symm_apply_apply z ▸ hS (tensorEquiv A B d p z)

/-- Linear maps out of a stalk of the product agree if they agree on tensor products of germs. -/
theorem tensor_eq {d : ℤ} {p : (tensor A B).space} {M : Type u} [AddCommGroup M] [Module K M]
    (f g : (tensor A B).degreeStalk d p →ₗ[K] M)
    (h : ∀ (ij : Deg d) a b, f (tensorGerm A B ij p a b) = g (tensorGerm A B ij p a b))
    (z : (tensor A B).degreeStalk d p) : f z = g z :=
  mem_of_tensorGerm_mem (LinearMap.eqLocus f g) h z

/-- The same for a product whose left factor is a product. -/
theorem tensor_eq₂ {C : GradedSpaceWithLocalSystem K} {d : ℤ} {p : (tensor (tensor A B) C).space}
    {M : Type u} [AddCommGroup M] [Module K M]
    (f g : (tensor (tensor A B) C).degreeStalk d p →ₗ[K] M)
    (h : ∀ (mk : Deg d) (ij : Deg mk.1.1) a b c,
      f (tensorGerm (tensor A B) C mk p (tensorGerm A B ij p.1 a b) c) =
        g (tensorGerm (tensor A B) C mk p (tensorGerm A B ij p.1 a b) c))
    (z : (tensor (tensor A B) C).degreeStalk d p) : f z = g z :=
  tensor_eq f g (fun mk w c => tensor_eq (f ∘ₗ (tensorGerm (tensor A B) C mk p).flip c)
    (g ∘ₗ (tensorGerm (tensor A B) C mk p).flip c) (fun ij a b => h mk ij a b c) w) z

/-- The same for a product whose right factor is a product. -/
theorem tensor_eq₂' {C : GradedSpaceWithLocalSystem K} {d : ℤ} {p : (tensor A (tensor B C)).space}
    {M : Type u} [AddCommGroup M] [Module K M]
    (f g : (tensor A (tensor B C)).degreeStalk d p →ₗ[K] M)
    (h : ∀ (im : Deg d) (jk : Deg im.1.2) a b c,
      f (tensorGerm A (tensor B C) im p a (tensorGerm B C jk p.2 b c)) =
        g (tensorGerm A (tensor B C) im p a (tensorGerm B C jk p.2 b c)))
    (z : (tensor A (tensor B C)).degreeStalk d p) : f z = g z :=
  tensor_eq f g (fun im a w => tensor_eq (f ∘ₗ tensorGerm A (tensor B C) im p a)
    (g ∘ₗ tensorGerm A (tensor B C) im p a) (fun jk b c => h im jk a b c) w) z

variable {A' B' C C' D : GradedSpaceWithLocalSystem K}

/-- The stalk map of a morphism, in degree `d` at `x`. -/
abbrev Hom.stalkMap (f : Hom A B) (d : ℤ) (x : A.space) :
    A.degreeStalk d x →ₗ[K] B.degreeStalk d (f.base x) :=
  (f.toHomOver d).stalkMap x

/-- Morphisms with the same map of spaces and the same stalk maps are equal. -/
theorem hom_ext (f g : A ⟶ B) (hb : Hom.base f = Hom.base g)
    (h : ∀ d x a, HEq (Hom.stalkMap f d x a) (Hom.stalkMap g d x a)) : f = g := by
  obtain ⟨b, φ⟩ := f
  obtain ⟨b', ψ⟩ := g
  cases hb
  refine congrArg (Hom.mk b) (funext fun d => ?_)
  have e : (φ d).stalkMap = (ψ d).stalkMap :=
    funext fun x => LinearMap.ext fun a => eq_of_heq (h d x a)
  cases hφ : φ d
  cases hψ : ψ d
  rw [hφ, hψ] at e
  cases e
  rfl

/-- A tensor product of germs of sections is induced if the images of the germs of the product of
the sections form a section. -/
theorem tensorGerm_mem_inducedGerms {Y : TopCat.{u}} {E' : Y.Sheaf (ModuleCat.{u} K)}
    {f : (tensor A B).space ⟶ Y} {d : ℤ}
    (L : ∀ p, (tensor A B).degreeStalk d p →ₗ[K] E'.presheaf.stalk (f p))
    (p : (tensor A B).space) (ij : Deg d) {U : Opens A.space} {U' : Opens B.space}
    (u : A.degreeSections ij.1.1 U) (v : B.degreeSections ij.1.2 U') (hu : p.1 ∈ U)
    (hv : p.2 ∈ U') {V : Opens Y} (t : E'.presheaf.obj (op V))
    (h : ∀ (q : (tensor A B).space) (h₁ : q.1 ∈ U) (h₂ : q.2 ∈ U'), ∃ hV : f q ∈ V,
      L q (tensorGerm A B ij q (((A.system ij.1.1).sheaf.presheaf.germ U q.1 h₁).hom u)
        (((B.system ij.1.2).sheaf.presheaf.germ U' q.2 h₂).hom v)) =
          (E'.presheaf.germ V (f q) hV).hom t) :
    tensorGerm A B ij p (((A.system ij.1.1).sheaf.presheaf.germ U p.1 hu).hom u)
      (((B.system ij.1.2).sheaf.presheaf.germ U' p.2 hv).hom v) ∈
        TopCat.Sheaf.HomOver.inducedGerms L p := by
  refine ⟨box A B U U', ⟨hu, hv⟩, boxSection A B ij u v, germ_boxSection A B ij u v p hu hv,
    V, t, _, (box A B U U').isOpen.mem_nhds ⟨hu, hv⟩, fun q hq => ?_⟩
  obtain ⟨hV, e⟩ := h q hq.1 hq.2
  exact ⟨hq, hV, (congrArg (L q) (germ_boxSection A B ij u v q hq.1 hq.2)).trans e⟩

/-- The stalk maps of `tensorMap` are induced by sections. -/
theorem tensorMap_induced (f : A ⟶ A') (g : B ⟶ B') (d : ℤ) (p : (tensor A B).space) (z : (tensor A B).degreeStalk d p) :
    z ∈ TopCat.Sheaf.HomOver.inducedGerms (E := ((tensor A B).system d).sheaf)
      (E' := ((tensor A' B').system d).sheaf) (f := TopCat.ofHom ⟨Prod.map (Hom.base f) (Hom.base g), (Hom.base f).hom.continuous.prodMap (Hom.base g).hom.continuous⟩)
      (fun p => tensorLift p fun ij => (tensorGerm A' B' ij (Hom.base f p.1, Hom.base g p.2)).compl₁₂ (Hom.stalkMap f ij.1.1 p.1) (Hom.stalkMap g ij.1.2 p.2)) p := by
  refine mem_of_tensorGerm_mem (A := A) (B := B) _ (fun ij a b => ?_) z
  obtain ⟨U, hu, u, rfl⟩ := (A.system ij.1.1).sheaf.presheaf.exists_germ_eq a
  obtain ⟨U', hv, v, rfl⟩ := (B.system ij.1.2).sheaf.presheaf.exists_germ_eq b
  obtain ⟨V, t, N, hN, ht⟩ := (Hom.toHomOver f ij.1.1).locallyInduced U u p.1 hu
  obtain ⟨V', t', N', hN', ht'⟩ := (Hom.toHomOver g ij.1.2).locallyInduced U' v p.2 hv
  obtain ⟨O, hON, hO, hpO⟩ := mem_nhds_iff.1 hN
  obtain ⟨O', hON', hO', hpO'⟩ := mem_nhds_iff.1 hN'
  let u' : A.degreeSections ij.1.1 (U ⊓ ⟨O, hO⟩) :=
    (A.system ij.1.1).sheaf.presheaf.map (homOfLE inf_le_left).op u
  let v' : B.degreeSections ij.1.2 (U' ⊓ ⟨O', hO'⟩) :=
    (B.system ij.1.2).sheaf.presheaf.map (homOfLE inf_le_left).op v
  rw [← (A.system ij.1.1).sheaf.presheaf.germ_res_apply (homOfLE inf_le_left) p.1
      (show p.1 ∈ U ⊓ ⟨O, hO⟩ from ⟨hu, hpO⟩) u,
    ← (B.system ij.1.2).sheaf.presheaf.germ_res_apply (homOfLE inf_le_left) p.2
      (show p.2 ∈ U' ⊓ ⟨O', hO'⟩ from ⟨hv, hpO'⟩) v]
  refine tensorGerm_mem_inducedGerms _ p ij u' v' ⟨hu, hpO⟩ ⟨hv, hpO'⟩
    (boxSection A' B' ij t t') fun q h₁ h₂ => ?_
  obtain ⟨hU, hV, e⟩ := ht q.1 (hON h₁.2)
  obtain ⟨hU', hV', e'⟩ := ht' q.2 (hON' h₂.2)
  refine ⟨⟨hV, hV'⟩, ?_⟩
  rw [tensorLift_tensorGerm]
  refine Eq.trans ?_ (germ_boxSection A' B' ij t t' (Hom.base f q.1, Hom.base g q.2) hV hV').symm
  exact congrArg₂ (fun a b => tensorGerm A' B' ij (Hom.base f q.1, Hom.base g q.2) a b)
    ((congrArg _ ((A.system ij.1.1).sheaf.presheaf.germ_res_apply _ q.1 h₁ u)).trans e)
    ((congrArg _ ((B.system ij.1.2).sheaf.presheaf.germ_res_apply _ q.2 h₂ v)).trans e')

/-- The product of two morphisms. -/
def tensorMap (f : A ⟶ A') (g : B ⟶ B') : tensor A B ⟶ tensor A' B' where
  base := TopCat.ofHom ⟨Prod.map (Hom.base f) (Hom.base g), (Hom.base f).hom.continuous.prodMap (Hom.base g).hom.continuous⟩
  toHomOver d := TopCat.Sheaf.HomOver.ofStalks (fun p => tensorLift p fun ij => (tensorGerm A' B' ij (Hom.base f p.1, Hom.base g p.2)).compl₁₂ (Hom.stalkMap f ij.1.1 p.1) (Hom.stalkMap g ij.1.2 p.2)) (tensorMap_induced f g d)

/-- A product of morphisms acts on `a ⊗ b` factor by factor. -/
theorem tensorMap_tensorGerm (f : A ⟶ A') (g : B ⟶ B') {d : ℤ} (ij : Deg d)
    (p : (tensor A B).space) (a : A.degreeStalk ij.1.1 p.1) (b : B.degreeStalk ij.1.2 p.2) :
    Hom.stalkMap (tensorMap f g) d p (tensorGerm A B ij p a b) =
      tensorGerm A' B' ij (Hom.base f p.1, Hom.base g p.2) (Hom.stalkMap f ij.1.1 p.1 a)
        (Hom.stalkMap g ij.1.2 p.2 b) :=
  tensorLift_tensorGerm p _ ij a b

variable (A B C)

/-- The degree of `E^i ⊗ (F^j ⊗ G^k)` from that of `(E^i ⊗ F^j) ⊗ G^k`. -/
abbrev Deg.assoc {d : ℤ} (mk : Deg d) (ij : Deg mk.1.1) : Deg d :=
  ⟨(ij.1.1, ij.1.2 + mk.1.2), by rw [← add_assoc, ij.2]; exact mk.2⟩

/-- The degree of `(E^i ⊗ F^j) ⊗ G^k` from that of `E^i ⊗ (F^j ⊗ G^k)`. -/
abbrev Deg.assocSymm {d : ℤ} (im : Deg d) (jk : Deg im.1.2) : Deg d :=
  ⟨(im.1.1 + jk.1.1, jk.1.2), by rw [add_assoc, jk.2]; exact im.2⟩

/-- The trilinear map `(a, b, c) ↦ a ⊗ (b ⊗ c)`. -/
def rightTensorGerm {d : ℤ} (im : Deg d) (jk : Deg im.1.2) (p : (tensor A (tensor B C)).space) :
    A.degreeStalk im.1.1 p.1 →ₗ[K] B.degreeStalk jk.1.1 p.2.1 →ₗ[K]
      C.degreeStalk jk.1.2 p.2.2 →ₗ[K] (tensor A (tensor B C)).degreeStalk d p :=
  (LinearMap.llcomp K (C.degreeStalk jk.1.2 p.2.2) ((tensor B C).degreeStalk im.1.2 p.2)
      ((tensor A (tensor B C)).degreeStalk d p) ∘ₗ tensorGerm A (tensor B C) im p).compl₂
    (tensorGerm B C jk p.2)

/-- The trilinear map `(a, b, c) ↦ (a ⊗ b) ⊗ c`. -/
def leftTensorGerm {d : ℤ} (mk : Deg d) (ij : Deg mk.1.1) (p : (tensor (tensor A B) C).space) :
    A.degreeStalk ij.1.1 p.1.1 →ₗ[K] B.degreeStalk ij.1.2 p.1.2 →ₗ[K]
      C.degreeStalk mk.1.2 p.2 →ₗ[K] (tensor (tensor A B) C).degreeStalk d p :=
  (tensorGerm A B ij p.1).compr₂ (tensorGerm (tensor A B) C mk p)

/-- The trilinear map `(b, c, a) ↦ (a ⊗ b) ⊗ c` used to reassociate to the left. -/
def leftTensorGermFlip {d : ℤ} (im : Deg d) (jk : Deg im.1.2)
    (p : (tensor A (tensor B C)).space) :
    B.degreeStalk jk.1.1 p.2.1 →ₗ[K] C.degreeStalk jk.1.2 p.2.2 →ₗ[K]
      A.degreeStalk im.1.1 p.1 →ₗ[K] (tensor (tensor A B) C).degreeStalk d ((p.1, p.2.1), p.2.2) :=
  LinearMap.lflip.toLinearMap ∘ₗ (leftTensorGerm A B C (Deg.assocSymm im jk)
    ⟨(im.1.1, jk.1.1), rfl⟩ ((p.1, p.2.1), p.2.2)).flip

/-- The linear map `(a ⊗ b) ⊗ c ↦ a ⊗ (b ⊗ c)` of stalks. -/
def assocStalk (d : ℤ) (p : (tensor (tensor A B) C).space) :
    (tensor (tensor A B) C).degreeStalk d p →ₗ[K]
      (tensor A (tensor B C)).degreeStalk d (p.1.1, (p.1.2, p.2)) :=
  tensorLift p fun mk => tensorLift p.1 fun ij =>
    rightTensorGerm A B C (Deg.assoc mk ij) ⟨(ij.1.2, mk.1.2), rfl⟩ (p.1.1, (p.1.2, p.2))

/-- `assocStalk` takes `(a ⊗ b) ⊗ c` to `a ⊗ (b ⊗ c)`. -/
theorem assocStalk_tensorGerm {d : ℤ} (mk : Deg d) (ij : Deg mk.1.1)
    (p : (tensor (tensor A B) C).space) (a : A.degreeStalk ij.1.1 p.1.1)
    (b : B.degreeStalk ij.1.2 p.1.2) (c : C.degreeStalk mk.1.2 p.2) :
    assocStalk A B C d p (tensorGerm (tensor A B) C mk p (tensorGerm A B ij p.1 a b) c) =
      tensorGerm A (tensor B C) (Deg.assoc mk ij) (p.1.1, (p.1.2, p.2)) a
        (tensorGerm B C ⟨(ij.1.2, mk.1.2), rfl⟩ (p.1.2, p.2) b c) := by
  rw [assocStalk, tensorLift_tensorGerm, tensorLift_tensorGerm]
  rfl

/-- The linear map `a ⊗ (b ⊗ c) ↦ (a ⊗ b) ⊗ c` of stalks. -/
def assocInvStalk (d : ℤ) (p : (tensor A (tensor B C)).space) :
    (tensor A (tensor B C)).degreeStalk d p →ₗ[K]
      (tensor (tensor A B) C).degreeStalk d ((p.1, p.2.1), p.2.2) :=
  tensorLift p fun im =>
    LinearMap.flip (tensorLift p.2 fun jk => leftTensorGermFlip A B C im jk p)

/-- `assocInvStalk` takes `a ⊗ (b ⊗ c)` to `(a ⊗ b) ⊗ c`. -/
theorem assocInvStalk_tensorGerm {d : ℤ} (im : Deg d) (jk : Deg im.1.2)
    (p : (tensor A (tensor B C)).space) (a : A.degreeStalk im.1.1 p.1)
    (b : B.degreeStalk jk.1.1 p.2.1) (c : C.degreeStalk jk.1.2 p.2.2) :
    assocInvStalk A B C d p (tensorGerm A (tensor B C) im p a (tensorGerm B C jk p.2 b c)) =
      tensorGerm (tensor A B) C (Deg.assocSymm im jk) ((p.1, p.2.1), p.2.2)
        (tensorGerm A B ⟨(im.1.1, jk.1.1), rfl⟩ (p.1, p.2.1) a b) c := by
  rw [assocInvStalk, tensorLift_tensorGerm, LinearMap.flip_apply, tensorLift_tensorGerm]
  rfl

/-- The stalk maps of `assocHom` are induced by sections. -/
theorem assocHom_induced (d : ℤ) (p : (tensor (tensor A B) C).space) (z : (tensor (tensor A B) C).degreeStalk d p) :
    z ∈ TopCat.Sheaf.HomOver.inducedGerms (E := ((tensor (tensor A B) C).system d).sheaf)
      (E' := ((tensor A (tensor B C)).system d).sheaf) (f := TopCat.ofHom ⟨fun p => (p.1.1, (p.1.2, p.2)), (continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd)⟩)
      (fun p => assocStalk A B C d p) p := by
  refine mem_of_tensorGerm_mem (A := tensor A B) (B := C) _ (fun mk w c => ?_) z
  refine mem_of_tensorGerm_mem (A := A) (B := B) ((TopCat.Sheaf.HomOver.inducedGerms _ p).comap
    ((tensorGerm (tensor A B) C mk p).flip c)) (fun ij a b => ?_) w
  obtain ⟨U, hu, u, rfl⟩ := (A.system ij.1.1).sheaf.presheaf.exists_germ_eq a
  obtain ⟨U', hv, v, rfl⟩ := (B.system ij.1.2).sheaf.presheaf.exists_germ_eq b
  obtain ⟨U'', hw, w', rfl⟩ := (C.system mk.1.2).sheaf.presheaf.exists_germ_eq c
  rw [Submodule.mem_comap, LinearMap.flip_apply, ← germ_boxSection A B ij u v p.1 hu hv]
  refine tensorGerm_mem_inducedGerms _ p mk (boxSection A B ij u v) w' ⟨hu, hv⟩ hw
    (boxSection A (tensor B C) (Deg.assoc mk ij) u
      (boxSection B C ⟨(ij.1.2, mk.1.2), rfl⟩ v w')) fun q h₁ h₂ => ?_
  refine ⟨⟨h₁.1, h₁.2, h₂⟩, ?_⟩
  rw [germ_boxSection A B ij u v q.1 h₁.1 h₁.2, assocStalk_tensorGerm]
  refine Eq.trans ?_ (germ_boxSection A (tensor B C) (Deg.assoc mk ij) u _
    (q.1.1, (q.1.2, q.2)) h₁.1 (show (q.1.2, q.2) ∈ box B C U' U'' from ⟨h₁.2, h₂⟩)).symm
  exact congrArg (tensorGerm A (tensor B C) (Deg.assoc mk ij) (q.1.1, (q.1.2, q.2)) _)
    (germ_boxSection B C ⟨(ij.1.2, mk.1.2), rfl⟩ v w' (q.1.2, q.2) h₁.2 h₂).symm

/-- The reassociation `(E ⊗ F) ⊗ G → E ⊗ (F ⊗ G)` over `((x, y), z) ↦ (x, (y, z))`. -/
def assocHom : tensor (tensor A B) C ⟶ tensor A (tensor B C) where
  base := TopCat.ofHom ⟨fun p => (p.1.1, (p.1.2, p.2)), (continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd)⟩
  toHomOver d := TopCat.Sheaf.HomOver.ofStalks (fun p => assocStalk A B C d p) (assocHom_induced A B C d)

/-- The stalk maps of `assocInv` are induced by sections. -/
theorem assocInv_induced (d : ℤ) (p : (tensor A (tensor B C)).space) (z : (tensor A (tensor B C)).degreeStalk d p) :
    z ∈ TopCat.Sheaf.HomOver.inducedGerms (E := ((tensor A (tensor B C)).system d).sheaf)
      (E' := ((tensor (tensor A B) C).system d).sheaf) (f := TopCat.ofHom ⟨fun p => ((p.1, p.2.1), p.2.2), (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)⟩)
      (fun p => assocInvStalk A B C d p) p := by
  refine mem_of_tensorGerm_mem (A := A) (B := tensor B C) _ (fun im a w => ?_) z
  refine mem_of_tensorGerm_mem (A := B) (B := C) ((TopCat.Sheaf.HomOver.inducedGerms _ p).comap
    (tensorGerm A (tensor B C) im p a)) (fun jk b c => ?_) w
  obtain ⟨U, hu, u, rfl⟩ := (A.system im.1.1).sheaf.presheaf.exists_germ_eq a
  obtain ⟨U', hv, v, rfl⟩ := (B.system jk.1.1).sheaf.presheaf.exists_germ_eq b
  obtain ⟨U'', hw, w', rfl⟩ := (C.system jk.1.2).sheaf.presheaf.exists_germ_eq c
  rw [Submodule.mem_comap, ← germ_boxSection B C jk v w' p.2 hv hw]
  refine tensorGerm_mem_inducedGerms _ p im u (boxSection B C jk v w') hu ⟨hv, hw⟩
    (boxSection (tensor A B) C (Deg.assocSymm im jk)
      (boxSection A B ⟨(im.1.1, jk.1.1), rfl⟩ u v) w') fun q h₁ h₂ => ?_
  refine ⟨⟨⟨h₁, h₂.1⟩, h₂.2⟩, ?_⟩
  rw [germ_boxSection B C jk v w' q.2 h₂.1 h₂.2, assocInvStalk_tensorGerm]
  refine Eq.trans ?_ (germ_boxSection (tensor A B) C (Deg.assocSymm im jk) _ w'
    ((q.1, q.2.1), q.2.2) (show (q.1, q.2.1) ∈ box A B U U' from ⟨h₁, h₂.1⟩) h₂.2).symm
  exact congrArg (fun a' => tensorGerm (tensor A B) C (Deg.assocSymm im jk)
    ((q.1, q.2.1), q.2.2) a' _)
    (germ_boxSection A B ⟨(im.1.1, jk.1.1), rfl⟩ u v (q.1, q.2.1) h₁ h₂.1).symm

/-- The reassociation `E ⊗ (F ⊗ G) → (E ⊗ F) ⊗ G` over `(x, (y, z)) ↦ ((x, y), z)`. -/
def assocInv : tensor A (tensor B C) ⟶ tensor (tensor A B) C where
  base := TopCat.ofHom ⟨fun p => ((p.1, p.2.1), p.2.2), (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)⟩
  toHomOver d := TopCat.Sheaf.HomOver.ofStalks (fun p => assocInvStalk A B C d p) (assocInv_induced A B C d)

/-- Reassociation takes `(a ⊗ b) ⊗ c` to `a ⊗ (b ⊗ c)`. -/
theorem assocHom_tensorGerm {d : ℤ} (mk : Deg d) (ij : Deg mk.1.1)
    (p : (tensor (tensor A B) C).space) (a : A.degreeStalk ij.1.1 p.1.1)
    (b : B.degreeStalk ij.1.2 p.1.2) (c : C.degreeStalk mk.1.2 p.2) :
    Hom.stalkMap (assocHom A B C) d p
        (tensorGerm (tensor A B) C mk p (tensorGerm A B ij p.1 a b) c) =
      tensorGerm A (tensor B C) (Deg.assoc mk ij) (p.1.1, (p.1.2, p.2)) a
        (tensorGerm B C ⟨(ij.1.2, mk.1.2), rfl⟩ (p.1.2, p.2) b c) :=
  assocStalk_tensorGerm A B C mk ij p a b c

/-- Reassociation back takes `a ⊗ (b ⊗ c)` to `(a ⊗ b) ⊗ c`. -/
theorem assocInv_tensorGerm {d : ℤ} (im : Deg d) (jk : Deg im.1.2)
    (p : (tensor A (tensor B C)).space) (a : A.degreeStalk im.1.1 p.1)
    (b : B.degreeStalk jk.1.1 p.2.1) (c : C.degreeStalk jk.1.2 p.2.2) :
    Hom.stalkMap (assocInv A B C) d p
        (tensorGerm A (tensor B C) im p a (tensorGerm B C jk p.2 b c)) =
      tensorGerm (tensor A B) C (Deg.assocSymm im jk) ((p.1, p.2.1), p.2.2)
        (tensorGerm A B ⟨(im.1.1, jk.1.1), rfl⟩ (p.1, p.2.1) a b) c :=
  assocInvStalk_tensorGerm A B C im jk p a b c

/-- The lines of the unit: `K` in degree `0`, and `0` in every other degree. -/
def unitLine (K : Type u) [Field K] (d : ℤ) : Submodule K K :=
  if d = 0 then ⊤ else ⊥

/-- The unit: the point with `K` in degree `0`. -/
abbrev unit (K : Type u) [Field K] : GradedSpaceWithLocalSystem K where
  space := TopCat.of PUnit.{u + 1}
  system d :=
    { sheaf := (constantSheaf (Opens.grothendieckTopology (TopCat.of PUnit.{u + 1}))
        (ModuleCat.{u} K)).obj (ModuleCat.of K (unitLine K d))
      isLocallyConstant := fun _ => ⟨⊤, trivial, TopCat.isConstant_sheafRestrict_constantSheaf ⊤ _⟩ }
  exists_isConstant _ := ⟨⊤, trivial, fun _ => TopCat.isConstant_sheafRestrict_constantSheaf ⊤ _⟩

/-- A germ of the unit, read in its line. -/
def unitStalkEquiv (d : ℤ) (x : (unit K).space) : (unit K).degreeStalk d x ≃ₗ[K] unitLine K d :=
  (TopCat.constantSheafStalkIso (TopCat.of PUnit.{u + 1}) (ModuleCat.of K (unitLine K d))
    x).toLinearEquiv

/-- A germ of the unit, read as a scalar. -/
def unitVal (d : ℤ) (x : (unit K).space) : (unit K).degreeStalk d x →ₗ[K] K :=
  (unitLine K d).subtype ∘ₗ (unitStalkEquiv d x).toLinearMap

/-- The germ `1` of the unit, in degree `0`. -/
def unitOne (x : (unit K).space) : (unit K).degreeStalk 0 x :=
  (unitStalkEquiv 0 x).symm ⟨1, by simp [unitLine]⟩

/-- The scalar of the germ `1` is `1`. -/
theorem unitVal_unitOne (x : (unit K).space) : unitVal 0 x (unitOne x) = (1 : K) := by
  simp only [unitVal, unitOne, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]
  rfl

/-- A germ of the unit in degree `0` is its scalar times `1`. -/
theorem unitVal_smul_unitOne (x : (unit K).space) (r : (unit K).degreeStalk 0 x) :
    unitVal 0 x r • unitOne x = r := by
  refine (unitStalkEquiv 0 x).injective (Subtype.ext ?_)
  simp [unitVal, unitOne]

/-- The germs of the unit vanish outside degree `0`. -/
theorem eq_zero_of_unit {i : ℤ} (hi : i ≠ 0) (x : (unit K).space)
    (r : (unit K).degreeStalk i x) : r = 0 := by
  refine (unitStalkEquiv i x).injective (Subtype.ext ?_)
  rw [map_zero]
  simpa [unitLine, hi] using (unitStalkEquiv i x r).2

/-- A stalk of degree `j` as one of degree `d`, when `j = d`; zero otherwise. -/
def castDeg (j d : ℤ) (x : A.space) : A.degreeStalk j x →ₗ[K] A.degreeStalk d x :=
  if h : j = d then h ▸ LinearMap.id else 0

/-- Within one degree `castDeg` is the identity. -/
theorem castDeg_self (j : ℤ) (x : A.space) (a : A.degreeStalk j x) : castDeg A j j x a = a := by
  simp [castDeg]

/-- Between different degrees `castDeg` is zero. -/
theorem castDeg_of_ne {j d : ℤ} (h : j ≠ d) (x : A.space) : castDeg A j d x = 0 :=
  dif_neg h

/-- The linear map `r ⊗ a ↦ r a` of stalks. -/
def leftUnitStalk (d : ℤ) (p : (tensor (unit K) A).space) :
    (tensor (unit K) A).degreeStalk d p →ₗ[K] A.degreeStalk d p.2 :=
  tensorLift p fun ij =>
    ((LinearMap.lsmul K (A.degreeStalk d p.2)) ∘ₗ unitVal ij.1.1 p.1).compl₂
      (castDeg A ij.1.2 d p.2)

/-- `leftUnitStalk` takes `r ⊗ a` to `r a`. -/
theorem leftUnitStalk_tensorGerm {d : ℤ} (ij : Deg d) (p : (tensor (unit K) A).space)
    (r : (unit K).degreeStalk ij.1.1 p.1) (a : A.degreeStalk ij.1.2 p.2) :
    leftUnitStalk A d p (tensorGerm (unit K) A ij p r a) =
      unitVal ij.1.1 p.1 r • castDeg A ij.1.2 d p.2 a :=
  tensorLift_tensorGerm p _ ij r a

/-- The linear map `a ⊗ r ↦ r a` of stalks. -/
def rightUnitStalk (d : ℤ) (p : (tensor A (unit K)).space) :
    (tensor A (unit K)).degreeStalk d p →ₗ[K] A.degreeStalk d p.1 :=
  tensorLift p fun ij =>
    (((LinearMap.lsmul K (A.degreeStalk d p.1)) ∘ₗ unitVal ij.1.2 p.2).compl₂
      (castDeg A ij.1.1 d p.1)).flip

/-- `rightUnitStalk` takes `a ⊗ r` to `r a`. -/
theorem rightUnitStalk_tensorGerm {d : ℤ} (ij : Deg d) (p : (tensor A (unit K)).space)
    (a : A.degreeStalk ij.1.1 p.1) (r : (unit K).degreeStalk ij.1.2 p.2) :
    rightUnitStalk A d p (tensorGerm A (unit K) ij p a r) =
      unitVal ij.1.2 p.2 r • castDeg A ij.1.1 d p.1 a :=
  tensorLift_tensorGerm p _ ij a r

/-- The stalk maps of `leftUnitHom` are induced by sections. -/
theorem leftUnitHom_induced (d : ℤ) (p : (tensor (unit K) A).space) (z : (tensor (unit K) A).degreeStalk d p) :
    z ∈ TopCat.Sheaf.HomOver.inducedGerms (E := ((tensor (unit K) A).system d).sheaf)
      (E' := ((A).system d).sheaf) (f := TopCat.ofHom ⟨fun p => p.2, continuous_snd⟩)
      (fun p => leftUnitStalk A d p) p := by
  refine mem_of_tensorGerm_mem (A := unit K) (B := A) _ (fun ij r a => ?_) z
  obtain ⟨⟨i, j⟩, hij⟩ := ij
  by_cases hi : i = 0
  · subst hi
    obtain rfl : j = d := by simpa using hij
    obtain ⟨W, hW, s, rfl⟩ := ((unit K).system 0).sheaf.presheaf.exists_germ_eq r
    obtain ⟨U, hU, v, rfl⟩ := (A.system j).sheaf.presheaf.exists_germ_eq a
    refine tensorGerm_mem_inducedGerms _ p ⟨(0, j), hij⟩ s v hW hU
      (unitVal 0 p.1 ((((unit K).system 0).sheaf.presheaf.germ W p.1 hW).hom s) • v)
      fun q h₁ h₂ => ⟨h₂, ?_⟩
    obtain ⟨⟨⟩, q₂⟩ := q
    obtain ⟨⟨⟩, p₂⟩ := p
    rw [leftUnitStalk_tensorGerm, castDeg_self, map_smul]
    rfl
  · rw [eq_zero_of_unit hi p.1 r, LinearMap.map_zero₂]
    exact Submodule.zero_mem _

/-- The left unit isomorphism `K ⊗ E → E`. -/
def leftUnitHom : tensor (unit K) A ⟶ A where
  base := TopCat.ofHom ⟨fun p => p.2, continuous_snd⟩
  toHomOver d := TopCat.Sheaf.HomOver.ofStalks (fun p => leftUnitStalk A d p) (leftUnitHom_induced A d)

/-- The stalk maps of `leftUnitInv` are induced by sections. -/
theorem leftUnitInv_induced (d : ℤ) (x : (A).space) (a : (A).degreeStalk d x) :
    a ∈ TopCat.Sheaf.HomOver.inducedGerms (E := ((A).system d).sheaf)
      (E' := ((tensor (unit K) A).system d).sheaf) (f := TopCat.ofHom ⟨fun x => (PUnit.unit, x), continuous_const.prodMk continuous_id⟩)
      (fun x => tensorGerm (unit K) A ⟨(0, d), zero_add d⟩ (PUnit.unit, x) (unitOne PUnit.unit)) x := by
  obtain ⟨W, hW, s, hs⟩ :=
    ((unit K).system 0).sheaf.presheaf.exists_germ_eq (unitOne (K := K) PUnit.unit)
  obtain ⟨U, hU, v, rfl⟩ := (A.system d).sheaf.presheaf.exists_germ_eq a
  refine ⟨U, hU, v, rfl, box (unit K) A W U,
    boxSection (unit K) A ⟨(0, d), zero_add d⟩ s v, U, U.isOpen.mem_nhds hU,
    fun y hy => ⟨hy, ⟨hW, hy⟩, ?_⟩⟩
  refine Eq.trans ?_ (germ_boxSection (unit K) A ⟨(0, d), zero_add d⟩ s v
    (PUnit.unit, y) hW hy).symm
  exact congrArg (fun r => tensorGerm (unit K) A ⟨(0, d), zero_add d⟩ (PUnit.unit, y) r _)
    hs.symm

/-- The inverse `E → K ⊗ E`, `a ↦ 1 ⊗ a`. -/
def leftUnitInv : A ⟶ tensor (unit K) A where
  base := TopCat.ofHom ⟨fun x => (PUnit.unit, x), continuous_const.prodMk continuous_id⟩
  toHomOver d := TopCat.Sheaf.HomOver.ofStalks (fun x => tensorGerm (unit K) A ⟨(0, d), zero_add d⟩ (PUnit.unit, x) (unitOne PUnit.unit)) (leftUnitInv_induced A d)

/-- The stalk maps of `rightUnitHom` are induced by sections. -/
theorem rightUnitHom_induced (d : ℤ) (p : (tensor A (unit K)).space) (z : (tensor A (unit K)).degreeStalk d p) :
    z ∈ TopCat.Sheaf.HomOver.inducedGerms (E := ((tensor A (unit K)).system d).sheaf)
      (E' := ((A).system d).sheaf) (f := TopCat.ofHom ⟨fun p => p.1, continuous_fst⟩)
      (fun p => rightUnitStalk A d p) p := by
  refine mem_of_tensorGerm_mem (A := A) (B := unit K) _ (fun ij a r => ?_) z
  obtain ⟨⟨j, i⟩, hij⟩ := ij
  by_cases hi : i = 0
  · subst hi
    obtain rfl : j = d := by simpa using hij
    obtain ⟨W, hW, s, rfl⟩ := ((unit K).system 0).sheaf.presheaf.exists_germ_eq r
    obtain ⟨U, hU, v, rfl⟩ := (A.system j).sheaf.presheaf.exists_germ_eq a
    refine tensorGerm_mem_inducedGerms _ p ⟨(j, 0), hij⟩ v s hU hW
      (unitVal 0 p.2 ((((unit K).system 0).sheaf.presheaf.germ W p.2 hW).hom s) • v)
      fun q h₁ h₂ => ⟨h₁, ?_⟩
    obtain ⟨q₁, ⟨⟩⟩ := q
    obtain ⟨p₁, ⟨⟩⟩ := p
    rw [rightUnitStalk_tensorGerm, castDeg_self, map_smul]
    rfl
  · rw [eq_zero_of_unit hi p.2 r, map_zero]
    exact Submodule.zero_mem _

/-- The right unit isomorphism `E ⊗ K → E`. -/
def rightUnitHom : tensor A (unit K) ⟶ A where
  base := TopCat.ofHom ⟨fun p => p.1, continuous_fst⟩
  toHomOver d := TopCat.Sheaf.HomOver.ofStalks (fun p => rightUnitStalk A d p) (rightUnitHom_induced A d)

/-- The stalk maps of `rightUnitInv` are induced by sections. -/
theorem rightUnitInv_induced (d : ℤ) (x : (A).space) (a : (A).degreeStalk d x) :
    a ∈ TopCat.Sheaf.HomOver.inducedGerms (E := ((A).system d).sheaf)
      (E' := ((tensor A (unit K)).system d).sheaf) (f := TopCat.ofHom ⟨fun x => (x, PUnit.unit), continuous_id.prodMk continuous_const⟩)
      (fun x => (tensorGerm A (unit K) ⟨(d, 0), add_zero d⟩ (x, PUnit.unit)).flip (unitOne PUnit.unit)) x := by
  obtain ⟨W, hW, s, hs⟩ :=
    ((unit K).system 0).sheaf.presheaf.exists_germ_eq (unitOne (K := K) PUnit.unit)
  obtain ⟨U, hU, v, rfl⟩ := (A.system d).sheaf.presheaf.exists_germ_eq a
  refine ⟨U, hU, v, rfl, box A (unit K) U W,
    boxSection A (unit K) ⟨(d, 0), add_zero d⟩ v s, U, U.isOpen.mem_nhds hU,
    fun y hy => ⟨hy, ⟨hy, hW⟩, ?_⟩⟩
  refine Eq.trans ?_ (germ_boxSection A (unit K) ⟨(d, 0), add_zero d⟩ v s
    (y, PUnit.unit) hy hW).symm
  exact congrArg (tensorGerm A (unit K) ⟨(d, 0), add_zero d⟩ (y, PUnit.unit) _) hs.symm

/-- The inverse `E → E ⊗ K`, `a ↦ a ⊗ 1`. -/
def rightUnitInv : A ⟶ tensor A (unit K) where
  base := TopCat.ofHom ⟨fun x => (x, PUnit.unit), continuous_id.prodMk continuous_const⟩
  toHomOver d := TopCat.Sheaf.HomOver.ofStalks (fun x => (tensorGerm A (unit K) ⟨(d, 0), add_zero d⟩ (x, PUnit.unit)).flip (unitOne PUnit.unit)) (rightUnitInv_induced A d)

/-- The degree `(j, i)` of `F^j ⊗ E^i` from `(i, j)`. -/
abbrev Deg.swap {d : ℤ} (ij : Deg d) : Deg d :=
  ⟨(ij.1.2, ij.1.1), by rw [add_comm]; exact ij.2⟩

/-- The linear map `a ⊗ b ↦ (-1)^{ij} b ⊗ a` of stalks. -/
def braidStalk (d : ℤ) (p : (tensor A B).space) :
    (tensor A B).degreeStalk d p →ₗ[K] (tensor B A).degreeStalk d (p.2, p.1) :=
  tensorLift p fun ij =>
    ((koszulSign ij.1.1 ij.1.2 : ℤ) : K) • (tensorGerm B A (Deg.swap ij) (p.2, p.1)).flip

/-- `braidStalk` takes `a ⊗ b` to `(-1)^{ij} b ⊗ a`. -/
theorem braidStalk_tensorGerm {d : ℤ} (ij : Deg d) (p : (tensor A B).space)
    (a : A.degreeStalk ij.1.1 p.1) (b : B.degreeStalk ij.1.2 p.2) :
    braidStalk A B d p (tensorGerm A B ij p a b) =
      ((koszulSign ij.1.1 ij.1.2 : ℤ) : K) • tensorGerm B A (Deg.swap ij) (p.2, p.1) b a :=
  tensorLift_tensorGerm p _ ij a b

/-- The stalk maps of `braidHom` are induced by sections. -/
theorem braidHom_induced (d : ℤ) (p : (tensor A B).space) (z : (tensor A B).degreeStalk d p) :
    z ∈ TopCat.Sheaf.HomOver.inducedGerms (E := ((tensor A B).system d).sheaf)
      (E' := ((tensor B A).system d).sheaf) (f := TopCat.ofHom ⟨fun p => (p.2, p.1), continuous_snd.prodMk continuous_fst⟩)
      (fun p => braidStalk A B d p) p := by
  refine mem_of_tensorGerm_mem (A := A) (B := B) _ (fun ij a b => ?_) z
  obtain ⟨U, hu, u, rfl⟩ := (A.system ij.1.1).sheaf.presheaf.exists_germ_eq a
  obtain ⟨U', hv, v, rfl⟩ := (B.system ij.1.2).sheaf.presheaf.exists_germ_eq b
  refine tensorGerm_mem_inducedGerms _ p ij u v hu hv
    (((koszulSign ij.1.1 ij.1.2 : ℤ) : K) • boxSection B A (Deg.swap ij) v u)
    fun q h₁ h₂ => ⟨⟨h₂, h₁⟩, ?_⟩
  rw [braidStalk_tensorGerm, map_smul]
  exact congrArg _ (germ_boxSection B A (Deg.swap ij) v u (q.2, q.1) h₂ h₁).symm

/-- The interchange `(X, E) ⊗ (Y, F) → (Y, F) ⊗ (X, E)` over the swap, with the Koszul sign. -/
def braidHom : tensor A B ⟶ tensor B A where
  base := TopCat.ofHom ⟨fun p => (p.2, p.1), continuous_snd.prodMk continuous_fst⟩
  toHomOver d := TopCat.Sheaf.HomOver.ofStalks (fun p => braidStalk A B d p) (braidHom_induced A B d)

variable {A B C}

/-- The Koszul sign squares to one. -/
theorem koszulSign_mul_swap (i j : ℤ) :
    ((koszulSign j i : ℤ) : K) * ((koszulSign i j : ℤ) : K) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, koszulSign, koszulSign, mul_comm j i, ← zpow_add,
    ← two_mul, zpow_mul]
  norm_num

/-- The Koszul sign is multiplicative in its second degree. -/
theorem koszulSign_add_right (i j k : ℤ) :
    ((koszulSign i (j + k) : ℤ) : K) = (koszulSign i j : ℤ) * (koszulSign i k : ℤ) := by
  rw [← Int.cast_mul, ← Units.val_mul, koszulSign, koszulSign, koszulSign, mul_add, zpow_add]

/-- The Koszul sign is multiplicative in its first degree. -/
theorem koszulSign_add_left (i j k : ℤ) :
    ((koszulSign (i + j) k : ℤ) : K) = (koszulSign i k : ℤ) * (koszulSign j k : ℤ) := by
  rw [← Int.cast_mul, ← Units.val_mul, koszulSign, koszulSign, koszulSign, add_mul, zpow_add]

/-- A composite of morphisms acts on stalks by composing. -/
theorem stalkMap_comp_apply (f : A ⟶ B) (g : B ⟶ C) (d : ℤ) (x : A.space)
    (a : A.degreeStalk d x) :
    Hom.stalkMap (f ≫ g) d x a = Hom.stalkMap g d (Hom.base f x) (Hom.stalkMap f d x a) :=
  rfl

/-- The left unit isomorphism takes `r ⊗ a` to `r a`. -/
theorem leftUnitHom_tensorGerm {d : ℤ} (ij : Deg d) (p : (tensor (unit K) A).space)
    (r : (unit K).degreeStalk ij.1.1 p.1) (a : A.degreeStalk ij.1.2 p.2) :
    Hom.stalkMap (leftUnitHom A) d p (tensorGerm (unit K) A ij p r a) =
      unitVal ij.1.1 p.1 r • castDeg A ij.1.2 d p.2 a :=
  leftUnitStalk_tensorGerm A ij p r a

/-- The right unit isomorphism takes `a ⊗ r` to `r a`. -/
theorem rightUnitHom_tensorGerm {d : ℤ} (ij : Deg d) (p : (tensor A (unit K)).space)
    (a : A.degreeStalk ij.1.1 p.1) (r : (unit K).degreeStalk ij.1.2 p.2) :
    Hom.stalkMap (rightUnitHom A) d p (tensorGerm A (unit K) ij p a r) =
      unitVal ij.1.2 p.2 r • castDeg A ij.1.1 d p.1 a :=
  rightUnitStalk_tensorGerm A ij p a r

/-- The interchange takes `a ⊗ b` to `(-1)^{ij} b ⊗ a`. -/
theorem braidHom_tensorGerm {d : ℤ} (ij : Deg d) (p : (tensor A B).space)
    (a : A.degreeStalk ij.1.1 p.1) (b : B.degreeStalk ij.1.2 p.2) :
    Hom.stalkMap (braidHom A B) d p (tensorGerm A B ij p a b) =
      ((koszulSign ij.1.1 ij.1.2 : ℤ) : K) • tensorGerm B A (Deg.swap ij) (p.2, p.1) b a :=
  braidStalk_tensorGerm A B ij p a b

/-- Morphisms out of a product agree if they agree over one map on tensor products of germs. -/
theorem hom_ext_tensor (f g : tensor A B ⟶ D) (hb : Hom.base f = Hom.base g)
    (h : ∀ d p (ij : Deg d) a b, HEq (Hom.stalkMap f d p (tensorGerm A B ij p a b))
      (Hom.stalkMap g d p (tensorGerm A B ij p a b))) : f = g := by
  obtain ⟨b₀, φ⟩ := f
  obtain ⟨b₁, ψ⟩ := g
  cases hb
  exact hom_ext _ _ rfl fun d p z => heq_of_eq
    (tensor_eq _ _ (fun ij a b => eq_of_heq (h d p ij a b)) z)

/-- Morphisms out of `(E ⊗ F) ⊗ G` agree if they agree over one map on the tensors of germs. -/
theorem hom_ext_tensor₂ (f g : tensor (tensor A B) C ⟶ D) (hb : Hom.base f = Hom.base g)
    (h : ∀ d p (mk : Deg d) (ij : Deg mk.1.1) a b c,
      HEq (Hom.stalkMap f d p (tensorGerm (tensor A B) C mk p (tensorGerm A B ij p.1 a b) c))
        (Hom.stalkMap g d p (tensorGerm (tensor A B) C mk p (tensorGerm A B ij p.1 a b) c))) :
    f = g := by
  obtain ⟨b₀, φ⟩ := f
  obtain ⟨b₁, ψ⟩ := g
  cases hb
  exact hom_ext _ _ rfl fun d p z => heq_of_eq
    (tensor_eq₂ _ _ (fun mk ij a b c => eq_of_heq (h d p mk ij a b c)) z)

/-- Morphisms out of `E ⊗ (F ⊗ G)` agree if they agree over one map on the tensors of germs. -/
theorem hom_ext_tensor₂' (f g : tensor A (tensor B C) ⟶ D) (hb : Hom.base f = Hom.base g)
    (h : ∀ d p (im : Deg d) (jk : Deg im.1.2) a b c,
      HEq (Hom.stalkMap f d p (tensorGerm A (tensor B C) im p a (tensorGerm B C jk p.2 b c)))
        (Hom.stalkMap g d p (tensorGerm A (tensor B C) im p a (tensorGerm B C jk p.2 b c)))) :
    f = g := by
  obtain ⟨b₀, φ⟩ := f
  obtain ⟨b₁, ψ⟩ := g
  cases hb
  exact hom_ext _ _ rfl fun d p z => heq_of_eq
    (tensor_eq₂' _ _ (fun im jk a b c => eq_of_heq (h d p im jk a b c)) z)

variable (A B C)

/-- `assocHom` followed by `assocInv` is the identity. -/
theorem assocIso_hom_inv : assocHom A B C ≫ assocInv A B C = 𝟙 (tensor (tensor A B) C) :=
  hom_ext_tensor₂ _ _ rfl fun d p mk ij a b c => by
  obtain ⟨⟨m, k⟩, hmk⟩ := mk
  obtain ⟨⟨i, j⟩, hij⟩ := ij
  dsimp only at hij
  subst hij
  exact heq_of_eq ((congrArg (Hom.stalkMap (assocInv A B C) d (p.1.1, (p.1.2, p.2)))
    (assocHom_tensorGerm A B C ⟨(i + j, k), hmk⟩ ⟨(i, j), rfl⟩ p a b c)).trans
      (assocInv_tensorGerm A B C (Deg.assoc ⟨(i + j, k), hmk⟩ ⟨(i, j), rfl⟩) ⟨(j, k), rfl⟩
        (p.1.1, (p.1.2, p.2)) a b c))

/-- `assocInv` followed by `assocHom` is the identity. -/
theorem assocIso_inv_hom : assocInv A B C ≫ assocHom A B C = 𝟙 (tensor A (tensor B C)) :=
  hom_ext_tensor₂' _ _ rfl fun d p im jk a b c => by
  obtain ⟨⟨i, n⟩, hin⟩ := im
  obtain ⟨⟨j, k⟩, hjk⟩ := jk
  dsimp only at hjk
  subst hjk
  exact heq_of_eq ((congrArg (Hom.stalkMap (assocHom A B C) d ((p.1, p.2.1), p.2.2))
    (assocInv_tensorGerm A B C ⟨(i, j + k), hin⟩ ⟨(j, k), rfl⟩ p a b c)).trans
      (assocHom_tensorGerm A B C (Deg.assocSymm ⟨(i, j + k), hin⟩ ⟨(j, k), rfl⟩) ⟨(i, j), rfl⟩
        ((p.1, p.2.1), p.2.2) a b c))

/-- The associativity isomorphism. -/
def assocIso : tensor (tensor A B) C ≅ tensor A (tensor B C) where
  hom := assocHom A B C
  inv := assocInv A B C
  hom_inv_id := assocIso_hom_inv A B C
  inv_hom_id := assocIso_inv_hom A B C

/-- `leftUnitHom` followed by `leftUnitInv` is the identity. -/
theorem leftUnitIso_hom_inv : leftUnitHom A ≫ leftUnitInv A = 𝟙 (tensor (unit K) A) :=
  hom_ext_tensor _ _ rfl fun d p ij r a => by
  obtain ⟨⟨⟩, x⟩ := p
  obtain ⟨⟨i, j⟩, hij⟩ := ij
  refine heq_of_eq ?_
  rw [stalkMap_comp_apply, leftUnitHom_tensorGerm]
  change Hom.stalkMap (leftUnitInv A) d x
    (unitVal i PUnit.unit r • castDeg A j d x a) =
      tensorGerm (unit K) A ⟨(i, j), hij⟩ (PUnit.unit, x) r a
  by_cases hi : i = 0
  · subst hi
    obtain rfl : j = d := by simpa using hij
    rw [castDeg_self, map_smul]
    exact ((LinearMap.map_smul₂ (tensorGerm (unit K) A ⟨(0, j), zero_add j⟩ (PUnit.unit, x))
      _ (unitOne PUnit.unit) a).symm).trans (congrArg (fun r' => tensorGerm (unit K) A
        ⟨(0, j), zero_add j⟩ (PUnit.unit, x) r' a) (unitVal_smul_unitOne PUnit.unit r))
  · rw [eq_zero_of_unit hi PUnit.unit r, map_zero, zero_smul, map_zero, LinearMap.map_zero₂]
    rfl

/-- `leftUnitInv` followed by `leftUnitHom` is the identity. -/
theorem leftUnitIso_inv_hom : leftUnitInv A ≫ leftUnitHom A = 𝟙 (A) :=
  hom_ext _ _ rfl fun d x a => by
  refine heq_of_eq ?_
  refine (leftUnitHom_tensorGerm ⟨(0, d), zero_add d⟩ (PUnit.unit, x)
    (unitOne PUnit.unit) a).trans ?_
  rw [unitVal_unitOne, one_smul, castDeg_self]
  rfl

/-- The left unit isomorphism. -/
def leftUnitIso : tensor (unit K) A ≅ A where
  hom := leftUnitHom A
  inv := leftUnitInv A
  hom_inv_id := leftUnitIso_hom_inv A
  inv_hom_id := leftUnitIso_inv_hom A

/-- `rightUnitHom` followed by `rightUnitInv` is the identity. -/
theorem rightUnitIso_hom_inv : rightUnitHom A ≫ rightUnitInv A = 𝟙 (tensor A (unit K)) :=
  hom_ext_tensor _ _ rfl fun d p ij a r => by
  obtain ⟨x, ⟨⟩⟩ := p
  obtain ⟨⟨j, i⟩, hij⟩ := ij
  refine heq_of_eq ?_
  rw [stalkMap_comp_apply, rightUnitHom_tensorGerm]
  change Hom.stalkMap (rightUnitInv A) d x
    (unitVal i PUnit.unit r • castDeg A j d x a) =
      tensorGerm A (unit K) ⟨(j, i), hij⟩ (x, PUnit.unit) a r
  by_cases hi : i = 0
  · subst hi
    obtain rfl : j = d := by simpa using hij
    rw [castDeg_self, map_smul]
    exact ((map_smul (tensorGerm A (unit K) ⟨(j, 0), add_zero j⟩ (x, PUnit.unit) a)
      _ (unitOne PUnit.unit)).symm).trans (congrArg (tensorGerm A (unit K)
        ⟨(j, 0), add_zero j⟩ (x, PUnit.unit) a) (unitVal_smul_unitOne PUnit.unit r))
  · rw [eq_zero_of_unit hi PUnit.unit r, map_zero, zero_smul, map_zero, map_zero]
    rfl

/-- `rightUnitInv` followed by `rightUnitHom` is the identity. -/
theorem rightUnitIso_inv_hom : rightUnitInv A ≫ rightUnitHom A = 𝟙 (A) :=
  hom_ext _ _ rfl fun d x a => by
  refine heq_of_eq ?_
  refine (rightUnitHom_tensorGerm ⟨(d, 0), add_zero d⟩ (x, PUnit.unit)
    a (unitOne PUnit.unit)).trans ?_
  rw [unitVal_unitOne, one_smul, castDeg_self]
  rfl

/-- The right unit isomorphism. -/
def rightUnitIso : tensor A (unit K) ≅ A where
  hom := rightUnitHom A
  inv := rightUnitInv A
  hom_inv_id := rightUnitIso_hom_inv A
  inv_hom_id := rightUnitIso_inv_hom A

/-- `braidHom` followed by `braidHom` is the identity. -/
theorem braidIso_hom_inv : braidHom A B ≫ braidHom B A = 𝟙 (tensor A B) :=
  hom_ext_tensor _ _ rfl fun d p ij a b => by
  refine heq_of_eq ?_
  rw [stalkMap_comp_apply, braidHom_tensorGerm]
  refine (map_smul _ _ _).trans ?_
  refine (congrArg _ (braidHom_tensorGerm (Deg.swap ij) (p.2, p.1) b a)).trans ?_
  exact (smul_smul _ _ _).trans ((congrArg (· • _)
    (koszulSign_mul_swap (K := K) ij.1.2 ij.1.1)).trans (one_smul K _))

/-- `braidHom` followed by `braidHom` is the identity. -/
theorem braidIso_inv_hom : braidHom B A ≫ braidHom A B = 𝟙 (tensor B A) :=
  hom_ext_tensor _ _ rfl fun d p ij a b => by
  refine heq_of_eq ?_
  rw [stalkMap_comp_apply, braidHom_tensorGerm]
  refine (map_smul _ _ _).trans ?_
  refine (congrArg _ (braidHom_tensorGerm (Deg.swap ij) (p.2, p.1) b a)).trans ?_
  exact (smul_smul _ _ _).trans ((congrArg (· • _)
    (koszulSign_mul_swap (K := K) ij.1.2 ij.1.1)).trans (one_smul K _))

/-- The interchange isomorphism. -/
def braidIso : tensor A B ≅ tensor B A where
  hom := braidHom A B
  inv := braidHom B A
  hom_inv_id := braidIso_hom_inv A B
  inv_hom_id := braidIso_inv_hom A B

/-- The product, unit and constraint isomorphisms. -/
instance monoidalStruct : MonoidalCategoryStruct (GradedSpaceWithLocalSystem K) where
  tensorObj X Y := tensor X Y
  whiskerLeft X _ _ f := tensorMap (𝟙 X) f
  whiskerRight f Y := tensorMap f (𝟙 Y)
  tensorHom f g := tensorMap f g
  tensorUnit := unit K
  associator X Y Z := assocIso X Y Z
  leftUnitor X := leftUnitIso X
  rightUnitor X := rightUnitIso X

variable {A B C}

/-- Morphisms out of `((E ⊗ F) ⊗ G) ⊗ H` agree if they agree over one map on the tensors of
germs. -/
theorem hom_ext_tensor₃ {E : GradedSpaceWithLocalSystem K}
    (f g : tensor (tensor (tensor A B) C) E ⟶ D) (hb : Hom.base f = Hom.base g)
    (h : ∀ d p (nl : Deg d) (mk : Deg nl.1.1) (ij : Deg mk.1.1) a b c e,
      HEq (Hom.stalkMap f d p (tensorGerm (tensor (tensor A B) C) E nl p
          (tensorGerm (tensor A B) C mk p.1 (tensorGerm A B ij p.1.1 a b) c) e))
        (Hom.stalkMap g d p (tensorGerm (tensor (tensor A B) C) E nl p
          (tensorGerm (tensor A B) C mk p.1 (tensorGerm A B ij p.1.1 a b) c) e))) : f = g := by
  obtain ⟨b₀, φ⟩ := f
  obtain ⟨b₁, ψ⟩ := g
  cases hb
  exact hom_ext_tensor _ _ rfl fun d p nl w e => heq_of_eq (tensor_eq₂ (A := A) (B := B) (C := C)
    (Hom.stalkMap ⟨b₀, φ⟩ d p ∘ₗ (tensorGerm (tensor (tensor A B) C) E nl p).flip e)
    (Hom.stalkMap ⟨b₀, ψ⟩ d p ∘ₗ (tensorGerm (tensor (tensor A B) C) E nl p).flip e)
    (fun mk ij a b c => eq_of_heq (h d p nl mk ij a b c e)) w)

/-- Morphisms commute with passing between equal degrees. -/
theorem stalkMap_castDeg (f : A ⟶ B) (j d : ℤ) (x : A.space) (a : A.degreeStalk j x) :
    Hom.stalkMap f d x (castDeg A j d x a) =
      castDeg B j d (Hom.base f x) (Hom.stalkMap f j x a) := by
  by_cases h : j = d
  · subst h
    rw [castDeg_self, castDeg_self]
  · rw [castDeg_of_ne A h, castDeg_of_ne B h, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- A tensor product of germs depends on its degrees only through their values. -/
theorem tensorGerm_castDeg {d : ℤ} {ij ij' : Deg d} (h : ij = ij') (p : (tensor A B).space)
    (a : A.degreeStalk ij.1.1 p.1) (b : B.degreeStalk ij.1.2 p.2) :
    tensorGerm A B ij' p (castDeg A ij.1.1 ij'.1.1 p.1 a) (castDeg B ij.1.2 ij'.1.2 p.2 b) =
      tensorGerm A B ij p a b := by
  subst h
  rw [castDeg_self, castDeg_self]

/-- `a ⊗ (b ⊗ c)` depends only on the degrees of `a`, `b` and `c`. -/
theorem tensorGerm_right_congr {d i j k n n' : ℤ} (h : i + n = d) (h' : i + n' = d)
    (g : j + k = n) (g' : j + k = n') (p : (tensor A (tensor B C)).space)
    (a : A.degreeStalk i p.1) (b : B.degreeStalk j p.2.1) (c : C.degreeStalk k p.2.2) :
    tensorGerm A (tensor B C) ⟨(i, n), h⟩ p a (tensorGerm B C ⟨(j, k), g⟩ p.2 b c) =
      tensorGerm A (tensor B C) ⟨(i, n'), h'⟩ p a (tensorGerm B C ⟨(j, k), g'⟩ p.2 b c) := by
  subst g g'
  rfl

/-- `(a ⊗ b) ⊗ c` depends only on the degrees of `a`, `b` and `c`. -/
theorem tensorGerm_left_congr {d i j k m m' : ℤ} (h : m + k = d) (h' : m' + k = d)
    (g : i + j = m) (g' : i + j = m') (p : (tensor (tensor A B) C).space)
    (a : A.degreeStalk i p.1.1) (b : B.degreeStalk j p.1.2) (c : C.degreeStalk k p.2) :
    tensorGerm (tensor A B) C ⟨(m, k), h⟩ p (tensorGerm A B ⟨(i, j), g⟩ p.1 a b) c =
      tensorGerm (tensor A B) C ⟨(m', k), h'⟩ p (tensorGerm A B ⟨(i, j), g'⟩ p.1 a b) c := by
  subst g g'
  rfl

/-- The value of a composite, from the values of its factors. -/
theorem stalkMap_comp_eq {d : ℤ} (f : A ⟶ B) (g : B ⟶ C) (x : A.space) {a : A.degreeStalk d x}
    {a' : B.degreeStalk d (Hom.base f x)} {a'' : C.degreeStalk d (Hom.base g (Hom.base f x))}
    (h : Hom.stalkMap f d x a = a') (h' : Hom.stalkMap g d (Hom.base f x) a' = a'') :
    Hom.stalkMap (f ≫ g) d x a = a'' :=
  (stalkMap_comp_apply f g d x a).trans ((congrArg _ h).trans h')

/-- The value of a morphism at a multiple of a germ. -/
theorem stalkMap_smul_eq {d : ℤ} (f : A ⟶ B) (x : A.space) (c : K) {a : A.degreeStalk d x}
    {a' : B.degreeStalk d (Hom.base f x)} (h : Hom.stalkMap f d x a = a') :
    Hom.stalkMap f d x (c • a) = c • a' :=
  (map_smul _ c a).trans (congrArg (c • ·) h)

/-- Products of composites are composites of products. -/
theorem tensorMap_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : GradedSpaceWithLocalSystem K} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    tensorMap f₁ f₂ ≫ tensorMap g₁ g₂ = tensorMap (f₁ ≫ g₁) (f₂ ≫ g₂) :=
  hom_ext_tensor _ _ rfl fun _ p ij a b => heq_of_eq <|
    (stalkMap_comp_eq (tensorMap f₁ f₂) (tensorMap g₁ g₂) p
      (tensorMap_tensorGerm f₁ f₂ ij p a b)
      (tensorMap_tensorGerm g₁ g₂ ij (Hom.base f₁ p.1, Hom.base f₂ p.2) _ _)).trans
    (tensorMap_tensorGerm (f₁ ≫ g₁) (f₂ ≫ g₂) ij p a b).symm

/-- Reassociation is natural. -/
theorem assocHom_natural {X₁ X₂ X₃ Y₁ Y₂ Y₃ : GradedSpaceWithLocalSystem K} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    tensorMap (tensorMap f₁ f₂) f₃ ≫ assocHom Y₁ Y₂ Y₃ =
      assocHom X₁ X₂ X₃ ≫ tensorMap f₁ (tensorMap f₂ f₃) :=
  hom_ext_tensor₂ _ _ rfl fun _ p mk ij a b c => heq_of_eq <|
    (stalkMap_comp_eq (tensorMap (tensorMap f₁ f₂) f₃) (assocHom Y₁ Y₂ Y₃) p
      ((tensorMap_tensorGerm (tensorMap f₁ f₂) f₃ mk p _ c).trans
        (congrArg (fun w => tensorGerm (tensor Y₁ Y₂) Y₃ mk
          ((Hom.base f₁ p.1.1, Hom.base f₂ p.1.2), Hom.base f₃ p.2) w
            (Hom.stalkMap f₃ mk.1.2 p.2 c))
          (tensorMap_tensorGerm f₁ f₂ ij p.1 a b)))
      (assocHom_tensorGerm Y₁ Y₂ Y₃ mk ij
        ((Hom.base f₁ p.1.1, Hom.base f₂ p.1.2), Hom.base f₃ p.2) _ _ _)).trans
    (stalkMap_comp_eq (assocHom X₁ X₂ X₃) (tensorMap f₁ (tensorMap f₂ f₃)) p
      (assocHom_tensorGerm X₁ X₂ X₃ mk ij p a b c)
      ((tensorMap_tensorGerm f₁ (tensorMap f₂ f₃) (Deg.assoc mk ij) (p.1.1, (p.1.2, p.2)) a _).trans
        (congrArg (tensorGerm Y₁ (tensor Y₂ Y₃) (Deg.assoc mk ij)
          (Hom.base f₁ p.1.1, (Hom.base f₂ p.1.2, Hom.base f₃ p.2))
            (Hom.stalkMap f₁ ij.1.1 p.1.1 a))
          (tensorMap_tensorGerm f₂ f₃ ⟨(ij.1.2, mk.1.2), rfl⟩ (p.1.2, p.2) b c)))).symm

/-- The left unit isomorphism is natural. -/
theorem leftUnitHom_natural (f : A ⟶ B) :
    tensorMap (𝟙 (unit K)) f ≫ leftUnitHom B = leftUnitHom A ≫ f :=
  hom_ext_tensor _ _ rfl fun d p ij r a => heq_of_eq <|
    (stalkMap_comp_eq (tensorMap (𝟙 (unit K)) f) (leftUnitHom B) p
      (tensorMap_tensorGerm (𝟙 (unit K)) f ij p r a)
      (leftUnitHom_tensorGerm ij (p.1, Hom.base f p.2) r _)).trans
    (stalkMap_comp_eq (leftUnitHom A) f p (leftUnitHom_tensorGerm ij p r a)
      (stalkMap_smul_eq f p.2 _ (stalkMap_castDeg f ij.1.2 d p.2 a))).symm

/-- The right unit isomorphism is natural. -/
theorem rightUnitHom_natural (f : A ⟶ B) :
    tensorMap f (𝟙 (unit K)) ≫ rightUnitHom B = rightUnitHom A ≫ f :=
  hom_ext_tensor _ _ rfl fun d p ij a r => heq_of_eq <|
    (stalkMap_comp_eq (tensorMap f (𝟙 (unit K))) (rightUnitHom B) p
      (tensorMap_tensorGerm f (𝟙 (unit K)) ij p a r)
      (rightUnitHom_tensorGerm ij (Hom.base f p.1, p.2) _ r)).trans
    (stalkMap_comp_eq (rightUnitHom A) f p (rightUnitHom_tensorGerm ij p a r)
      (stalkMap_smul_eq f p.1 _ (stalkMap_castDeg f ij.1.1 d p.1 a))).symm

/-- The pentagon. -/
theorem assocHom_pentagon (W X Y Z : GradedSpaceWithLocalSystem K) :
    tensorMap (assocHom W X Y) (𝟙 Z) ≫ assocHom W (tensor X Y) Z ≫
        tensorMap (𝟙 W) (assocHom X Y Z) =
      assocHom (tensor W X) Y Z ≫ assocHom W X (tensor Y Z) :=
  hom_ext_tensor₃ _ _ rfl fun d p nl mk ij a b c e => by
    obtain ⟨⟨n, l⟩, hd⟩ := nl
    obtain ⟨⟨m, k⟩, hn⟩ := mk
    obtain ⟨⟨i, j⟩, hm⟩ := ij
    obtain ⟨⟨⟨w, x⟩, y⟩, z⟩ := p
    dsimp only at hn hm a b c e
    subst hn hm
    refine heq_of_eq ?_
    refine (stalkMap_comp_eq _ _ _
      ((tensorMap_tensorGerm (assocHom W X Y) (𝟙 Z) ⟨(i + j + k, l), hd⟩ (((w, x), y), z) _ e).trans
        (congrArg (fun v => tensorGerm (tensor W (tensor X Y)) Z ⟨(i + j + k, l), hd⟩
          ((w, (x, y)), z) v e)
          (assocHom_tensorGerm W X Y ⟨(i + j, k), rfl⟩ ⟨(i, j), rfl⟩ ((w, x), y) a b c)))
      (stalkMap_comp_eq _ _ _
        (assocHom_tensorGerm W (tensor X Y) Z ⟨(i + j + k, l), hd⟩
          (Deg.assoc ⟨(i + j, k), rfl⟩ ⟨(i, j), rfl⟩) ((w, (x, y)), z) a _ e)
        ((tensorMap_tensorGerm (𝟙 W) (assocHom X Y Z)
          ⟨(i, j + k + l), by linarith [hd]⟩ (w, ((x, y), z)) a _).trans
          (congrArg (tensorGerm W (tensor X (tensor Y Z)) ⟨(i, j + k + l), by linarith [hd]⟩
            (w, (x, (y, z))) a)
            (assocHom_tensorGerm X Y Z ⟨(j + k, l), rfl⟩ ⟨(j, k), rfl⟩ ((x, y), z) b c e))))).trans ?_
    refine Eq.trans ?_ (stalkMap_comp_eq _ _ _
      (assocHom_tensorGerm (tensor W X) Y Z ⟨(i + j + k, l), hd⟩ ⟨(i + j, k), rfl⟩
        (((w, x), y), z) _ c e)
      (assocHom_tensorGerm W X (tensor Y Z) ⟨(i + j, k + l), by linarith [hd]⟩ ⟨(i, j), rfl⟩
        ((w, x), (y, z)) a b _)).symm
    exact tensorGerm_right_congr _ _ _ _ _ _ _ _

/-- The triangle. -/
theorem assocHom_triangle (X Y : GradedSpaceWithLocalSystem K) :
    assocHom X (unit K) Y ≫ tensorMap (𝟙 X) (leftUnitHom Y) =
      tensorMap (rightUnitHom X) (𝟙 Y) :=
  hom_ext_tensor₂ _ _ rfl fun d p mk ij a r b => by
    obtain ⟨⟨m, k⟩, hd⟩ := mk
    obtain ⟨⟨i, j⟩, hm⟩ := ij
    obtain ⟨⟨x, u₀⟩, y⟩ := p
    dsimp only at hd hm a r b
    refine heq_of_eq ?_
    refine (stalkMap_comp_eq _ _ _
      (assocHom_tensorGerm X (unit K) Y ⟨(m, k), hd⟩ ⟨(i, j), hm⟩ ((x, u₀), y) a r b)
      ((tensorMap_tensorGerm (𝟙 X) (leftUnitHom Y) (Deg.assoc ⟨(m, k), hd⟩ ⟨(i, j), hm⟩)
        (x, (u₀, y)) a _).trans
        ((congrArg (tensorGerm X Y (Deg.assoc ⟨(m, k), hd⟩ ⟨(i, j), hm⟩) (x, y) a)
          (leftUnitHom_tensorGerm ⟨(j, k), rfl⟩ (u₀, y) r b)).trans (map_smul _ _ _)))).trans ?_
    refine Eq.trans ?_ ((tensorMap_tensorGerm (rightUnitHom X) (𝟙 Y) ⟨(m, k), hd⟩
      ((x, u₀), y) _ b).trans ((congrArg (fun v => tensorGerm X Y ⟨(m, k), hd⟩ (x, y) v b)
        (rightUnitHom_tensorGerm ⟨(i, j), hm⟩ (x, u₀) a r)).trans
          (LinearMap.map_smul₂ _ _ _ _))).symm
    by_cases hj : j = 0
    · subst hj
      refine congrArg (fun v => unitVal 0 u₀ r • v) ?_
      have hi : i + k = d := by omega
      refine ((congrArg (fun a' => tensorGerm X Y _ (x, y) a' _)
        (castDeg_self X i x a).symm).trans (tensorGerm_castDeg (ij := ⟨(i, k), hi⟩)
          (ij' := ⟨(i, 0 + k), by omega⟩) (Subtype.ext (by simp)) (x, y) a b)).trans ?_
      exact ((congrArg (tensorGerm X Y ⟨(m, k), hd⟩ (x, y) _) (castDeg_self Y k y b).symm).trans
        (tensorGerm_castDeg (ij := ⟨(i, k), hi⟩) (ij' := ⟨(m, k), hd⟩)
          (Subtype.ext (Prod.ext (by dsimp only; omega) rfl)) (x, y) a b)).symm
    · rw [eq_zero_of_unit hj u₀ r, map_zero, zero_smul, zero_smul]

/-- The interchange is natural. -/
theorem braidHom_natural (f : A ⟶ A') (g : B ⟶ B') :
    tensorMap f g ≫ braidHom A' B' = braidHom A B ≫ tensorMap g f :=
  hom_ext_tensor _ _ rfl fun _ p ij a b => heq_of_eq <|
    (stalkMap_comp_eq (tensorMap f g) (braidHom A' B') p (tensorMap_tensorGerm f g ij p a b)
      (braidHom_tensorGerm ij (Hom.base f p.1, Hom.base g p.2) _ _)).trans
    (stalkMap_comp_eq (braidHom A B) (tensorMap g f) p (braidHom_tensorGerm ij p a b)
      (stalkMap_smul_eq (tensorMap g f) (p.2, p.1) _
        (tensorMap_tensorGerm g f (Deg.swap ij) (p.2, p.1) b a))).symm

/-- The first hexagon. -/
theorem braidHom_hexagon_forward (X Y Z : GradedSpaceWithLocalSystem K) :
    assocHom X Y Z ≫ braidHom X (tensor Y Z) ≫ assocHom Y Z X =
      tensorMap (braidHom X Y) (𝟙 Z) ≫ assocHom Y X Z ≫ tensorMap (𝟙 Y) (braidHom X Z) :=
  hom_ext_tensor₂ _ _ rfl fun d p mk ij a b c => by
    obtain ⟨⟨m, k⟩, hd⟩ := mk
    obtain ⟨⟨i, j⟩, hm⟩ := ij
    obtain ⟨⟨x, y⟩, z⟩ := p
    dsimp only at hd hm a b c
    subst hm
    refine heq_of_eq ?_
    have e₁ := assocHom_tensorGerm X Y Z ⟨(i + j, k), hd⟩ ⟨(i, j), rfl⟩ ((x, y), z) a b c
    have e₂ := braidHom_tensorGerm (A := X) (B := tensor Y Z) (⟨(i, j + k), by omega⟩ : Deg d)
      (x, (y, z)) a (tensorGerm Y Z ⟨(j, k), rfl⟩ (y, z) b c)
    have e₃ := stalkMap_smul_eq (assocHom Y Z X) ((y, z), x) (((koszulSign i (j + k) : ℤ) : K))
      (assocHom_tensorGerm Y Z X (⟨(j + k, i), by omega⟩ : Deg d) ⟨(j, k), rfl⟩
        ((y, z), x) b c a)
    have hl := stalkMap_comp_eq (assocHom X Y Z) (braidHom X (tensor Y Z) ≫ assocHom Y Z X)
      ((x, y), z) e₁
      (stalkMap_comp_eq (braidHom X (tensor Y Z)) (assocHom Y Z X) (x, (y, z)) e₂ e₃)
    have f₁ := ((tensorMap_tensorGerm (braidHom X Y) (𝟙 Z) ⟨(i + j, k), hd⟩ ((x, y), z)
      (tensorGerm X Y ⟨(i, j), rfl⟩ (x, y) a b) c).trans
        ((congrArg (fun v => tensorGerm (tensor Y X) Z ⟨(i + j, k), hd⟩ ((y, x), z) v c)
          (braidHom_tensorGerm ⟨(i, j), rfl⟩ (x, y) a b)).trans (LinearMap.map_smul₂ _ _ _ _)))
    have f₂ := stalkMap_smul_eq (assocHom Y X Z) ((y, x), z) (((koszulSign i j : ℤ) : K))
      (assocHom_tensorGerm Y X Z ⟨(i + j, k), hd⟩ (Deg.swap ⟨(i, j), rfl⟩) ((y, x), z) b a c)
    have f₃ := (tensorMap_tensorGerm (𝟙 Y) (braidHom X Z) (⟨(j, i + k), by omega⟩ : Deg d)
      (y, (x, z)) b (tensorGerm X Z ⟨(i, k), rfl⟩ (x, z) a c)).trans
        ((congrArg (tensorGerm Y (tensor Z X) (⟨(j, i + k), by omega⟩ : Deg d) (y, (z, x)) b)
          (braidHom_tensorGerm ⟨(i, k), rfl⟩ (x, z) a c)).trans (map_smul _ _ _))
    have f₄ := stalkMap_smul_eq (tensorMap (𝟙 Y) (braidHom X Z)) (y, (x, z))
      (((koszulSign i j : ℤ) : K)) f₃
    have hr := stalkMap_comp_eq (tensorMap (braidHom X Y) (𝟙 Z))
      (assocHom Y X Z ≫ tensorMap (𝟙 Y) (braidHom X Z)) ((x, y), z) f₁
      (stalkMap_comp_eq (assocHom Y X Z) (tensorMap (𝟙 Y) (braidHom X Z)) ((y, x), z) f₂ f₄)
    refine hl.trans (Eq.trans ?_ hr.symm)
    refine Eq.trans ?_ (smul_smul _ _ _).symm
    exact congrArg₂ (fun (r : K) (v : (tensor Y (tensor Z X)).degreeStalk d (y, (z, x))) => r • v)
      (koszulSign_add_right i j k) (tensorGerm_right_congr _ _ _ _ _ _ _ _)

/-- The second hexagon. -/
theorem braidHom_hexagon_reverse (X Y Z : GradedSpaceWithLocalSystem K) :
    assocInv X Y Z ≫ braidHom (tensor X Y) Z ≫ assocInv Z X Y =
      tensorMap (𝟙 X) (braidHom Y Z) ≫ assocInv X Z Y ≫ tensorMap (braidHom X Z) (𝟙 Y) :=
  hom_ext_tensor₂' _ _ rfl fun d p im jk a b c => by
    obtain ⟨⟨i, n⟩, hd⟩ := im
    obtain ⟨⟨j, k⟩, hn⟩ := jk
    obtain ⟨x, ⟨y, z⟩⟩ := p
    dsimp only at hd hn a b c
    subst hn
    refine heq_of_eq ?_
    have e₁ := assocInv_tensorGerm X Y Z ⟨(i, j + k), hd⟩ ⟨(j, k), rfl⟩ (x, (y, z)) a b c
    have e₂ := braidHom_tensorGerm (A := tensor X Y) (B := Z) (⟨(i + j, k), by omega⟩ : Deg d)
      ((x, y), z) (tensorGerm X Y ⟨(i, j), rfl⟩ (x, y) a b) c
    have e₃ := stalkMap_smul_eq (assocInv Z X Y) (z, (x, y)) (((koszulSign (i + j) k : ℤ) : K))
      (assocInv_tensorGerm Z X Y (⟨(k, i + j), by omega⟩ : Deg d) ⟨(i, j), rfl⟩
        (z, (x, y)) c a b)
    have hl := stalkMap_comp_eq (assocInv X Y Z) (braidHom (tensor X Y) Z ≫ assocInv Z X Y)
      (x, (y, z)) e₁
      (stalkMap_comp_eq (braidHom (tensor X Y) Z) (assocInv Z X Y) ((x, y), z) e₂ e₃)
    have f₁ := ((tensorMap_tensorGerm (𝟙 X) (braidHom Y Z) ⟨(i, j + k), hd⟩ (x, (y, z)) a
      (tensorGerm Y Z ⟨(j, k), rfl⟩ (y, z) b c)).trans
        ((congrArg (tensorGerm X (tensor Z Y) ⟨(i, j + k), hd⟩ (x, (z, y)) a)
          (braidHom_tensorGerm ⟨(j, k), rfl⟩ (y, z) b c)).trans (map_smul _ _ _)))
    have f₂ := stalkMap_smul_eq (assocInv X Z Y) (x, (z, y)) (((koszulSign j k : ℤ) : K))
      (assocInv_tensorGerm X Z Y ⟨(i, j + k), hd⟩ (Deg.swap ⟨(j, k), rfl⟩) (x, (z, y)) a c b)
    have dg : i + k + j = d := by omega
    have f₃ := (tensorMap_tensorGerm (braidHom X Z) (𝟙 Y) (⟨(i + k, j), dg⟩ : Deg d)
      ((x, z), y) (tensorGerm X Z ⟨(i, k), rfl⟩ (x, z) a c) b).trans
        ((congrArg (fun v => tensorGerm (tensor Z X) Y (⟨(i + k, j), dg⟩ : Deg d)
          ((z, x), y) v b) (braidHom_tensorGerm ⟨(i, k), rfl⟩ (x, z) a c)).trans
            (LinearMap.map_smul₂ _ _ _ _))
    have f₄ := stalkMap_smul_eq (tensorMap (braidHom X Z) (𝟙 Y)) ((x, z), y)
      (((koszulSign j k : ℤ) : K)) f₃
    have hr := stalkMap_comp_eq (tensorMap (𝟙 X) (braidHom Y Z))
      (assocInv X Z Y ≫ tensorMap (braidHom X Z) (𝟙 Y)) (x, (y, z)) f₁
      (stalkMap_comp_eq (assocInv X Z Y) (tensorMap (braidHom X Z) (𝟙 Y)) (x, (z, y)) f₂ f₄)
    refine hl.trans (Eq.trans ?_ hr.symm)
    refine Eq.trans ?_ (smul_smul _ _ _).symm
    exact congrArg₂ (fun (r : K) (v : (tensor (tensor Z X) Y).degreeStalk d ((z, x), y)) => r • v)
      ((koszulSign_add_left i j k).trans (mul_comm _ _)) (tensorGerm_left_congr _ _ _ _ _ _ _ _)

/-- The product of identities is the identity. -/
theorem tensorMap_id (X Y : GradedSpaceWithLocalSystem K) :
    tensorMap (𝟙 X) (𝟙 Y) = 𝟙 (tensor X Y) :=
  hom_ext_tensor _ _ rfl fun _ p ij a b => heq_of_eq (tensorMap_tensorGerm _ _ ij p a b)

/-- Spaces with graded local systems form a monoidal category: the product of `(X, E)` and
`(Y, F)` is `(X × Y, π₁*E ⊗ π₂*F)` with the graded tensor product on stalks, and the unit is the
point with `K` in degree `0`.

See more: costello-tcft-calabi-yau p.19 -/
instance monoidalCategory : MonoidalCategory (GradedSpaceWithLocalSystem K) :=
  MonoidalCategory.ofTensorHom (id_tensorHom_id := fun X Y => tensorMap_id X Y)
    (id_tensorHom := fun _ _ _ _ => rfl) (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => tensorMap_comp f₁ f₂ g₁ g₂)
    (associator_naturality := fun f₁ f₂ f₃ => assocHom_natural f₁ f₂ f₃)
    (leftUnitor_naturality := fun f => leftUnitHom_natural f)
    (rightUnitor_naturality := fun f => rightUnitHom_natural f)
    (pentagon := fun W X Y Z => assocHom_pentagon W X Y Z)
    (triangle := fun X Y => assocHom_triangle X Y)

/-- Spaces with graded local systems form a symmetric monoidal category: the interchange lies
over the swap of the factors and takes `a ⊗ b` to `(-1)^{ij} b ⊗ a` for `a` of degree `i` and `b`
of degree `j`.

See more: costello-tcft-calabi-yau p.19 -/
instance symmetricCategory : SymmetricCategory (GradedSpaceWithLocalSystem K) where
  braiding X Y := braidIso X Y
  braiding_naturality_right X _ _ f := braidHom_natural (𝟙 X) f
  braiding_naturality_left f Z := braidHom_natural f (𝟙 Z)
  hexagon_forward X Y Z := braidHom_hexagon_forward X Y Z
  hexagon_reverse X Y Z := braidHom_hexagon_reverse X Y Z
  symmetry X Y := (braidIso X Y).hom_inv_id

end GradedSpaceWithLocalSystem
