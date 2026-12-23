/-
Trivialisations of the points of the character stack.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Stack.Trivial

/-!
# Trivialisations of a point of the character stack

A trivialisation of a point `y` over an algebra `R` is a homomorphism to the points of the group
with values in an `R`-algebra, with points of the torsors of `y` there that carry the maps of `y`
to it.  Any map of the algebras under `R` gives a conjugation between two trivialisations, in a
functorial way, and each trivialisation gives a morphism from `y` to a point with trivial torsor.

## Main definitions

* `Stack.Cover`: a trivialisation;
* `Stack.Cover.arrow`: the conjugation of two trivialisations along a map of algebras;
* `Stack.Cover.baseCover`: the trivialisation over the torsor itself;
* `Stack.Cover.pullback`: the trivialisation of the source of a morphism;
* `Stack.Cover.toTrivial`: the morphism to the point with trivial torsor.
-/

open AffineGroup CategoryTheory
open scoped TensorProduct

universe u v

noncomputable section

namespace FactorizationHomology.Bridge.Stack

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
/-- The map of a torsor to a trivial torsor given by a point of it commutes with the coactions. -/
theorem trivialCoact_comp_act {R C : Type u} [CommRing R] [Algebra k R] [CommRing C] [Algebra k C]
    {P : Torsor k H R} (p : P.carrier →ₐ[k] C) :
    (Torsor.trivialCoact k H C).comp (P.act ((Torsor.trivialStr k H C).comp p) (univPoint C)) =
      (Algebra.TensorProduct.map (P.act ((Torsor.trivialStr k H C).comp p) (univPoint C))
        (AlgHom.id k H)).comp P.coact := by
  rw [comp_act]
  conv_rhs => rw [← act_includeLeft (P := P)]
  rw [comp_act, map_coact_univPoint, Algebra.TensorProduct.map_comp_includeLeft,
    comp_act, act_act]
  congr 1
  · rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc, Torsor.trivialCoact_comp_trivialStr]
  · exact congrArg (_ * ·) (Points.ext fun x => by simp)

/-- The unit section of a trivial torsor undoes the conjugation by the universal point. -/
theorem map_unitSection_conj {R : Type u} [CommRing R] [Algebra k R] (a : Points k H R) :
    Points.map Torsor.unitSection
      ((univPoint R)⁻¹ * Points.map (Torsor.trivialStr k H R) a * univPoint R) = a := by
  rw [map_mul, map_mul, map_inv, Torsor.map_unitSection_universalPoint, inv_one, one_mul, mul_one,
    ← Points.map_comp, Torsor.unitSection_comp_trivialStr, Points.map_id]

/-- A map of trivial torsors followed by the unit section is the translated unit section. -/
theorem act_unitSection_torsorMap {R S : Type u} [CommRing R] [Algebra k R] [CommRing S]
    [Algebra k S] (f : R →ₐ[k] S) (g : Points k H S) :
    (Torsor.trivial k H R).act (f.comp Torsor.unitSection) g⁻¹ =
      (Torsor.unitSection.comp (torsorMap f g) : R ⊗[k] H →ₐ[k] S) := by
  refine trivial_ext ?_ ?_
  · refine (act_comp_str _ _).trans ?_
    show (f.comp Torsor.unitSection).comp (Torsor.trivialStr k H R) = _
    rw [AlgHom.comp_assoc, Torsor.unitSection_comp_trivialStr, AlgHom.comp_assoc,
      torsorMap_comp_str, ← AlgHom.comp_assoc, Torsor.unitSection_comp_trivialStr,
      AlgHom.comp_id, AlgHom.id_comp]
  · refine (map_act_univPoint _ _).trans ?_
    show Points.map (f.comp Torsor.unitSection) (univPoint R) * _ = _
    rw [Points.map_comp, Points.map_comp, Torsor.map_unitSection_universalPoint,
      map_torsorMap_univPoint, map_mul, Torsor.map_unitSection_universalPoint, ← Points.map_comp,
      Torsor.unitSection_comp_trivialStr, map_one, one_mul, mul_one, Points.map_id]

variable {Γ : Type u} [Group Γ] {X : Type v} [TopologicalSpace X] [Unique (ZerothHomotopy X)]
  (e : ∀ c : ZerothHomotopy X, FundamentalGroup X c.out ≃* Γ)

/-- A trivialisation of a point of the character stack. -/
structure Cover (y : (CharacterStack k H X).obj) where
  /-- The trivial point. -/
  point : Canon.CharacterStackPoint (points k H) Γ
  /-- The map of the algebras. -/
  base : y.1 ⟶ point.ring
  /-- The points of the torsors. -/
  sec : ∀ c, (y.2 c).torsor.carrier →ₐ[k] point.ring
  /-- The points lie over the base. -/
  sec_str : ∀ c, (sec c).comp (y.2 c).torsor.str = base.hom
  /-- The points carry the maps of `y` to the homomorphism. -/
  sec_rep : ∀ c γ, Points.map (sec c) ((y.2 c).rep γ) = point.hom (e c γ)

namespace Cover

variable {e} {y : (CharacterStack k H X).obj} {c c' c'' : Cover e y}

section Arrow

variable (c c') (f : c.point.ring ⟶ c'.point.ring) (hf : c.base ≫ f = c'.base)
include hf

omit [Unique (ZerothHomotopy X)] in
theorem sec_comp_str (i : ZerothHomotopy X) :
    (c'.sec i).comp (y.2 i).torsor.str = (f.hom.comp (c.sec i)).comp (y.2 i).torsor.str := by
  rw [c'.sec_str, AlgHom.comp_assoc, c.sec_str, ← hf]
  rfl

/-- The point of the group that compares two trivialisations. -/
def difference : Points k H c'.point.ring :=
  translation (f.hom.comp (c.sec default)) (c'.sec default) (c.sec_comp_str c' f hf default)

theorem act_difference (i : ZerothHomotopy X) :
    (y.2 i).torsor.act (f.hom.comp (c.sec i)) (c.difference c' f hf) = c'.sec i := by
  obtain rfl := Unique.eq_default i
  exact act_translation _ _ _

theorem conj_difference (γ : Γ) :
    (c.difference c' f hf)⁻¹ * Points.map f.hom (c.point.hom γ) * c.difference c' f hf =
      c'.point.hom γ := by
  have h := map_rep_act (y.2 default).2 (f.hom.comp (c.sec default))
    (c.difference c' f hf) ((e default).symm γ)
  have h' : Points.map (c'.sec default) ((y.2 default).rep ((e default).symm γ)) =
      c'.point.hom γ :=
    (c'.sec_rep default _).trans (congrArg c'.point.hom ((e default).apply_symm_apply γ))
  have h'' : Points.map (f.hom.comp (c.sec default)) ((y.2 default).rep ((e default).symm γ)) =
      Points.map f.hom (c.point.hom γ) :=
    (Points.map_comp _ _ _).trans (congrArg (Points.map f.hom)
      ((c.sec_rep default _).trans (congrArg c.point.hom ((e default).apply_symm_apply γ))))
  exact ((congrArg (fun a => _ * a * _) h'').symm.trans h.symm).trans
    ((congrArg (fun s => Points.map s _) (c.act_difference c' f hf default)).trans h')

/-- The conjugation between two trivialisations over a map of algebras. -/
def arrow : c.point ⟶ c'.point where
  ringHom := f
  conj := (c.difference c' f hf)⁻¹
  conj_hom γ := by
    show (c.difference c' f hf)⁻¹ * Points.map f.hom (c.point.hom γ) *
      (c.difference c' f hf)⁻¹⁻¹ = (c'.point.hom γ : Points k H c'.point.ring)
    rw [inv_inv]
    exact c.conj_difference c' f hf γ

theorem arrow_eq_of_act {j : c.point ⟶ c'.point} (hr : j.ringHom = f) (g : Points k H c'.point.ring)
    (hc : j.conj = g⁻¹)
    (hg : (y.2 default).torsor.act (f.hom.comp (c.sec default)) g = c'.sec default) :
    c.arrow c' f hf = j :=
  Canon.CharacterStackPoint.Hom.ext hr.symm (by
    rw [hc]
    exact congrArg (·⁻¹) (eq_of_act_eq ((c.act_difference c' f hf default).trans hg.symm)))

end Arrow

theorem arrow_id (c : Cover e y) :
    c.arrow c (𝟙 _) (Category.comp_id _) = 𝟙 c.point :=
  arrow_eq_of_act _ _ _ _ rfl 1 inv_one.symm (act_one _)

theorem arrow_comp (f : c.point.ring ⟶ c'.point.ring) (hf : c.base ≫ f = c'.base)
    (f' : c'.point.ring ⟶ c''.point.ring) (hf' : c'.base ≫ f' = c''.base) :
    c.arrow c' f hf ≫ c'.arrow c'' f' hf' =
      c.arrow c'' (f ≫ f') (by rw [← Category.assoc, hf, hf']) := by
  refine (arrow_eq_of_act _ _ _ _ (j := c.arrow c' f hf ≫ c'.arrow c'' f' hf') rfl
    (Points.map f'.hom (c.difference c' f hf) * c'.difference c'' f' hf') ?_ ?_).symm
  · show (c'.difference c'' f' hf')⁻¹ * Points.map f'.hom (c.difference c' f hf)⁻¹ = _
    rw [mul_inv_rev, map_inv]
  · show (y.2 default).torsor.act ((f'.hom.comp f.hom).comp (c.sec default)) _ = _
    rw [← act_act, AlgHom.comp_assoc, ← comp_act, act_difference c c' f hf default,
      act_difference c' c'' f' hf' default]

section BaseCover

/-- The carriers of the torsors of a point are the one at the chosen component. -/
def toDefault (y : (CharacterStack k H X).obj) (i : ZerothHomotopy X) :
    (y.2 i).torsor.carrier →ₐ[k] (y.2 default).torsor.carrier :=
  (Unique.eq_default i).symm ▸ AlgHom.id k (y.2 default).torsor.carrier

variable (e) in
/-- The trivialisation given by a point of the torsor at the chosen component. -/
def ofSec (y : (CharacterStack k H X).obj) (C : CommAlgCat.{u} k)
    (s : (y.2 default).torsor.carrier →ₐ[k] C) : Cover e y where
  point := ⟨C, (Points.map s).comp ((y.2 default).rep.comp (e default).symm.toMonoidHom)⟩
  base := CommAlgCat.ofHom (s.comp (y.2 default).torsor.str)
  sec i := s.comp (toDefault y i)
  sec_str i := by
    obtain rfl := Unique.eq_default i
    rfl
  sec_rep i γ := by
    obtain rfl := Unique.eq_default i
    exact congrArg (fun δ => Points.map s ((y.2 default).rep δ))
      ((e default).symm_apply_apply γ).symm

variable (e) in
/-- The trivialisation over the torsor itself. -/
abbrev baseCover (y : (CharacterStack k H X).obj) : Cover e y :=
  ofSec e y (CommAlgCat.of k (y.2 default).torsor.carrier) (AlgHom.id k _)

/-- The map from the trivialisation over the torsor to any trivialisation. -/
theorem baseCover_comp (c : Cover e y) :
    (baseCover e y).base ≫ CommAlgCat.ofHom (c.sec default) = c.base :=
  CommAlgCat.hom_ext (c.sec_str default)

end BaseCover

section Pullback

variable {y' : (CharacterStack k H X).obj} (ψ : y ⟶ y')

/-- The trivialisation of the source of a morphism. -/
def pullback (c : Cover e y') : Cover e y where
  point := c.point
  base := (CharacterStack k H X).p.map ψ ≫ c.base
  sec i := (c.sec i).comp (ψ.1.2 i)
  sec_str i := by
    refine AlgHom.ext fun r => ?_
    have h₁ : ψ.1.2 i ((y.2 i).torsor.str r) = (y'.2 i).torsor.str (ψ.1.1.hom r) := (ψ.2 i).1.1 r
    exact (congrArg (c.sec i) h₁).trans (AlgHom.congr_fun (c.sec_str i) (ψ.1.1.hom r))
  sec_rep i γ := (congrArg (Points.map (c.sec i)) ((ψ.2 i).2 γ)).trans (c.sec_rep i γ)

omit [Unique (ZerothHomotopy X)] in
theorem pullback_comp_base {c c' : Cover e y'} (f : c.point.ring ⟶ c'.point.ring)
    (hf : c.base ≫ f = c'.base) : (c.pullback ψ).base ≫ f = (c'.pullback ψ).base :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hf)

theorem arrow_pullback {c c' : Cover e y'} (f : c.point.ring ⟶ c'.point.ring)
    (hf : c.base ≫ f = c'.base) :
    (c.pullback ψ).arrow (c'.pullback ψ) f (pullback_comp_base ψ f hf) = c.arrow c' f hf :=
  arrow_eq_of_act (c.pullback ψ) (c'.pullback ψ) f (pullback_comp_base ψ f hf)
    (j := c.arrow c' f hf) rfl (c.difference c' f hf) rfl <| by
    have h₁ := act_comp_isHom (ψ.2 default).1 (f.hom.comp (c.sec default))
      (c.difference c' f hf)
    rw [c.act_difference c' f hf default] at h₁
    exact h₁.symm

end Pullback

section ToTrivial

/-- The morphism to the point with trivial torsor given by a trivialisation. -/
def toTrivial (c : Cover e y) : y ⟶ trivialObj e c.point :=
  ⟨(c.base, fun i => (y.2 i).torsor.act
      ((Torsor.trivialStr k H c.point.ring).comp (c.sec i)) (univPoint c.point.ring)), fun i => by
    refine ⟨⟨fun r => ?_, fun b => ?_⟩, fun γ => ?_⟩
    · have h₁ := AlgHom.congr_fun (act_comp_str (P := (y.2 i).torsor)
        ((Torsor.trivialStr k H c.point.ring).comp (c.sec i)) (univPoint c.point.ring)) r
      exact h₁.trans
        (congrArg (Torsor.trivialStr k H c.point.ring) (AlgHom.congr_fun (c.sec_str i) r))
    · let η := (y.2 i).torsor.act
        ((Torsor.trivialStr k H c.point.ring).comp (c.sec i)) (univPoint c.point.ring)
      show Torsor.trivialCoact k H c.point.ring (η b) =
        Algebra.TensorProduct.map η (AlgHom.id k H) ((y.2 i).torsor.coact b)
      exact AlgHom.congr_fun
        (trivialCoact_comp_act (P := (y.2 i).torsor) (c.sec i)) b
    · show Points.map _ ((y.2 i).rep γ) = trivialRep e c.point i γ
      rw [trivialRep_apply]
      exact (map_rep_act (y.2 i).2 _ _ γ).trans (congrArg (fun a => _ * a * _)
        ((Points.map_comp _ _ _).trans
          (congrArg (Points.map (Torsor.trivialStr k H c.point.ring)) (c.sec_rep i γ))))⟩

theorem toTrivial_comp (f : c.point.ring ⟶ c'.point.ring) (hf : c.base ≫ f = c'.base) :
    c.toTrivial ≫ trivialMap e (c.arrow c' f hf) = c'.toTrivial := by
  refine Subtype.ext (Prod.ext hf (funext fun i => ?_))
  show (torsorMap f.hom (c.difference c' f hf)⁻¹).comp _ = _
  refine (comp_act _ _ _).trans ?_
  rw [map_torsorMap_univPoint, inv_inv, ← act_act, ← AlgHom.comp_assoc, torsorMap_comp_str,
    AlgHom.comp_assoc, ← comp_act, c.act_difference c' f hf i]
  rfl

omit [Unique (ZerothHomotopy X)] in
theorem comp_toTrivial {y' : (CharacterStack k H X).obj} (ψ : y ⟶ y') (c : Cover e y') :
    ψ ≫ c.toTrivial = (c.pullback ψ).toTrivial := by
  refine Subtype.ext (Prod.ext rfl (funext fun i => ?_))
  exact (act_comp_isHom (ψ.2 i).1 _ _).trans
    (congrArg (fun s => (y.2 i).torsor.act s _) (AlgHom.comp_assoc _ _ _))

end ToTrivial

section Unit

variable (e) in
/-- The tautological trivialisation of a point with trivial torsor. -/
def unit (q : Canon.CharacterStackPoint (points k H) Γ) : Cover e (trivialObj e q) where
  point := q
  base := 𝟙 q.ring
  sec _ := Torsor.unitSection
  sec_str _ := Torsor.unitSection_comp_trivialStr
  sec_rep i γ := by
    show Points.map Torsor.unitSection (trivialRep e q i γ) = q.hom (e i γ)
    rw [trivialRep_apply]
    exact map_unitSection_conj (q.hom (e i γ))

theorem arrow_unit {q q' : Canon.CharacterStackPoint (points k H) Γ} (j : q ⟶ q')
    (h : (unit e q).base ≫ j.ringHom = ((unit e q').pullback (trivialMap e j)).base) :
    (unit e q).arrow ((unit e q').pullback (trivialMap e j)) j.ringHom h = j := by
  refine arrow_eq_of_act (unit e q) ((unit e q').pullback (trivialMap e j)) _ h (j := j) rfl
    j.conj⁻¹ (inv_inv _).symm ?_
  exact act_unitSection_torsorMap j.ringHom.hom j.conj

end Unit

end Cover

end FactorizationHomology.Bridge.Stack
