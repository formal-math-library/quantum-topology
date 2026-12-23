/-
Representations of the gadget quiver supported at one vertex.
-/
import Canon.Lemmas.FieldTheoryResults.Spherical.Gadget.Abelian
import Mathlib.CategoryTheory.Simple
import Mathlib.Data.Finset.Max

/-!
# Representations supported at one vertex

A morphism of representations of the gadget is given by one component as soon as one of the
representations vanishes away from a vertex and the other one vanishes beyond it, because the
depth of the vertices increases along every arrow. So the representations supported at a vertex
form a copy of the monoidal category, and every simple representation is one of them.

* `FieldTheoryResults.Spherical.Gadget.Rep.homEquivOfSupported`: morphisms between representations
  supported at one vertex.
* `FieldTheoryResults.Spherical.Gadget.Rep.exists_supported_of_simple`: a simple representation is
  supported at one vertex.
-/

namespace FieldTheoryResults.Spherical.Gadget.Rep

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

variable {n : ℕ} {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  {G : C} {f : Fin n → (G ⊗ G ⟶ G)}

/-- A representation is supported at a vertex when it vanishes at every other vertex. -/
def IsSupported (X : Rep G f) (p : Vert n) : Prop :=
  ∀ q, q ≠ p → IsZero (X.obj q)

variable {X Y Z : Rep G f} {p q : Vert n}

/-- The family of morphisms with one nonzero member. -/
noncomputable def spot (p : Vert n) (h : X.obj p ⟶ Y.obj p) (q : Vert n) :
    X.obj q ⟶ Y.obj q :=
  if hq : q = p then eqToHom (by rw [hq]) ≫ h ≫ eqToHom (by rw [hq]) else 0

/-- The nonzero member of such a family. -/
@[simp]
theorem spot_self (h : X.obj p ⟶ Y.obj p) : spot p h p = h := by
  simp [spot]

/-- The other members of such a family vanish. -/
theorem spot_of_ne (h : X.obj p ⟶ Y.obj p) (hq : q ≠ p) : spot p h q = 0 :=
  dif_neg hq

omit [Abelian C] in
/-- Two morphisms agree when they agree at the vertex supporting the source. -/
theorem IsSupported.hom_ext_src (hX : X.IsSupported p) {φ ψ : X ⟶ Y} (h : φ.app p = ψ.app p) :
    φ = ψ :=
  Rep.hom_ext fun q => by
    by_cases hq : q = p
    · subst hq
      exact h
    · exact (hX q hq).eq_of_src _ _

omit [Abelian C] in
/-- Two morphisms agree when they agree at the vertex supporting the target. -/
theorem IsSupported.hom_ext_tgt (hY : Y.IsSupported p) {φ ψ : X ⟶ Y} (h : φ.app p = ψ.app p) :
    φ = ψ :=
  Rep.hom_ext fun q => by
    by_cases hq : q = p
    · subst hq
      exact h
    · exact (hY q hq).eq_of_tgt _ _

variable [MonoidalPreadditive C]

/-- The tensor product of the label with a zero object is a zero object. -/
theorem isZero_tensor {x : C} (h : IsZero x) : IsZero (G ⊗ x) :=
  (tensorLeft G).map_isZero h

/-- A morphism out of a representation supported at a vertex, from one component, into a
representation that vanishes beyond that vertex. -/
noncomputable def fromSupported (hX : X.IsSupported p) (h : X.obj p ⟶ Y.obj p)
    (hY : ∀ q, p.depth < q.depth → IsZero (Y.obj q)) : X ⟶ Y where
  app := spot p h
  comm_act e := by
    by_cases he : Vert.node e.src = p
    · exact (hY _ (he ▸ e.depth_lt)).eq_of_tgt _ _
    · exact (isZero_tensor (hX _ he)).eq_of_src _ _
  comm_arr e := by
    by_cases he : Vert.node e.src = p
    · exact (hY _ (he ▸ e.depth_lt)).eq_of_tgt _ _
    · exact (hX _ he).eq_of_src _ _
  comm_mark v j := by
    by_cases he : Vert.node v = p
    · exact (hY _ (he ▸ v.depth_lt)).eq_of_tgt _ _
    · exact (hX _ he).eq_of_src _ _

/-- A morphism into a representation supported at a vertex, from a component that kills the
arrows into that vertex. -/
noncomputable def toSupported (hY : Y.IsSupported p) (h : X.obj p ⟶ Y.obj p)
    (hact : ∀ e, X.act e ≫ spot p h (.node e.tgt) = 0)
    (harr : ∀ e, X.arr e ≫ spot p h (.node e.tgt) = 0)
    (hmark : ∀ v j, X.mark v j ≫ spot p h .top = 0) : X ⟶ Y where
  app := spot p h
  comm_act e := by
    rw [hact]
    by_cases he : Vert.node e.tgt = p
    · refine (congrArg (· ≫ Y.act e) ?_).trans zero_comp
      rw [spot_of_ne h fun hs => (hs ▸ he ▸ e.depth_lt).false]
      simp
    · exact (hY _ he).eq_of_tgt _ _
  comm_arr e := by
    rw [harr]
    by_cases he : Vert.node e.tgt = p
    · rw [spot_of_ne h fun hs => (hs ▸ he ▸ e.depth_lt).false, zero_comp]
    · exact (hY _ he).eq_of_tgt _ _
  comm_mark v j := by
    rw [hmark]
    by_cases he : Vert.top = p
    · rw [spot_of_ne h fun hs => (hs ▸ he ▸ v.depth_lt).false, zero_comp]
    · exact (hY _ he).eq_of_tgt _ _

/-- A morphism into a representation supported at a vertex, from one component, out of a
representation that vanishes before that vertex. -/
noncomputable def toSupportedOfBefore (hY : Y.IsSupported p) (h : X.obj p ⟶ Y.obj p)
    (hX : ∀ q, q.depth < p.depth → IsZero (X.obj q)) : X ⟶ Y :=
  toSupported hY h
    (fun e => by
      by_cases he : Vert.node e.tgt = p
      · exact (isZero_tensor (hX _ (he ▸ e.depth_lt))).eq_of_src _ _
      · rw [spot_of_ne h he, comp_zero])
    (fun e => by
      by_cases he : Vert.node e.tgt = p
      · exact (hX _ (he ▸ e.depth_lt)).eq_of_src _ _
      · rw [spot_of_ne h he, comp_zero])
    (fun v j => by
      by_cases he : Vert.top = p
      · exact (hX _ (he ▸ v.depth_lt)).eq_of_src _ _
      · rw [spot_of_ne h he, comp_zero])

/-- The component of a morphism out of a representation supported at a vertex. -/
@[simp]
theorem fromSupported_app (hX : X.IsSupported p) (h : X.obj p ⟶ Y.obj p)
    (hY : ∀ q, p.depth < q.depth → IsZero (Y.obj q)) : (fromSupported hX h hY).app p = h :=
  spot_self h

/-- The component of a morphism into a representation supported at a vertex. -/
@[simp]
theorem toSupported_app (hY : Y.IsSupported p) (h : X.obj p ⟶ Y.obj p)
    (hact : ∀ e, X.act e ≫ spot p h (.node e.tgt) = 0)
    (harr : ∀ e, X.arr e ≫ spot p h (.node e.tgt) = 0)
    (hmark : ∀ v j, X.mark v j ≫ spot p h .top = 0) :
    (toSupported hY h hact harr hmark).app p = h :=
  spot_self h

/-- The component of a morphism into a representation supported at a vertex. -/
@[simp]
theorem toSupportedOfBefore_app (hY : Y.IsSupported p) (h : X.obj p ⟶ Y.obj p)
    (hX : ∀ q, q.depth < p.depth → IsZero (X.obj q)) :
    (toSupportedOfBefore hY h hX).app p = h :=
  spot_self h

/-- A representation with one nonzero vertex is supported there. -/
theorem isSupported_single (p : Vert n) (x : C) :
    (single (G := G) (f := f) p x).IsSupported p :=
  fun _ hq => isZero_single_obj hq x

omit [Abelian C] [MonoidalPreadditive C] in
/-- A representation supported at a vertex vanishes at deeper vertices. -/
theorem IsSupported.isZero_of_lt (hX : X.IsSupported p) (h : p.depth < q.depth) :
    IsZero (X.obj q) :=
  hX q fun e => (e ▸ h).false

/-- Morphisms between two representations supported at one vertex are morphisms between their
objects at that vertex. -/
@[simps]
noncomputable def homEquivOfSupported (hX : X.IsSupported p) (hY : Y.IsSupported p) :
    (X ⟶ Y) ≃ (X.obj p ⟶ Y.obj p) where
  toFun φ := φ.app p
  invFun h := fromSupported hX h fun _ => hY.isZero_of_lt
  left_inv _ := hX.hom_ext_src (fromSupported_app hX _ _)
  right_inv h := fromSupported_app hX h _

/-- Two representations supported at one vertex are isomorphic when their objects there are. -/
noncomputable def isoOfSupported (hX : X.IsSupported p) (hY : Y.IsSupported p)
    (e : X.obj p ≅ Y.obj p) : X ≅ Y where
  hom := (homEquivOfSupported hX hY).symm e.hom
  inv := (homEquivOfSupported hY hX).symm e.inv
  hom_inv_id := hX.hom_ext_src (by simp)
  inv_hom_id := hY.hom_ext_src (by simp)

/-- A simple representation is supported at one vertex. -/
theorem exists_supported_of_simple [Simple X] : ∃ p, X.IsSupported p := by
  classical
  have hne : (Finset.univ.filter fun q => ¬IsZero (X.obj q)).Nonempty := by
    by_contra h
    refine Simple.not_isZero X (isZero_of_obj fun q => ?_)
    by_contra hq
    exact h ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩⟩
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image _ Vert.depth hne
  have hp' := (Finset.mem_filter.1 hp).2
  let ι : single p (X.obj p) ⟶ X :=
    fromSupported (isSupported_single p _) (eqToHom (single_obj_self p _)) fun q hq => by
      by_contra h
      exact absurd (hmax q (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)) (not_le.2 hq)
  have hι : ι.app p = eqToHom (single_obj_self p _) := fromSupported_app ..
  have : Mono ι := ⟨fun {Z} a b h => (isSupported_single p _).hom_ext_tgt (by
    have h' := congrArg (fun t => Hom.app t p) h
    simpa [hι, cancel_mono] using h')⟩
  have hne' : ι ≠ 0 := fun h => hp' <| by
    have h' := congrArg (fun t => Hom.app t p) h
    rw [hι, zero_app] at h'
    rw [IsZero.iff_id_eq_zero]
    simpa using congrArg (fun t => eqToHom (single_obj_self p (X.obj p)).symm ≫ t) h'
  have : IsIso ι := isIso_of_mono_of_nonzero hne'
  exact ⟨p, fun q hq => (isZero_single_obj (G := G) (f := f) hq (X.obj p)).of_iso
    ((ev q).mapIso (asIso ι).symm)⟩

end FieldTheoryResults.Spherical.Gadget.Rep
