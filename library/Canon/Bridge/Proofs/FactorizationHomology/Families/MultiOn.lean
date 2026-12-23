/-
Functors of the members of a family that depend on some of them, linearly in each.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Products.UniversalHom
import Canon.Lemmas.PrOperad.Inert
import Canon.Lemmas.PrOperad.Multilinear

/-!
# Functors of some of the members

* `IsMultiOn p Φ`: up to isomorphism, `Φ` is a functor of the members with the property `p`,
  cocontinuous and linear in each.
* `IsMultiOn.map_eq`, `IsMultiOn.isIso_map`: it only sees these members.
* `exists_iso_functor`: functors to a product with such coordinates are morphisms of families.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] {A A' T : PrOp.Fam.{w} k} {E E' : Pr.{w, w, w + 1} k}
  {p : Fin A.1 → Prop} {Φ Ψ : A.total ⥤ E.carrier}

/-- Up to isomorphism, a functor of the members with the property, cocontinuous and linear in each
of them. -/
def IsMultiOn (p : Fin A.1 → Prop) (Φ : A.total ⥤ E.carrier) : Prop :=
  ∃ g : A ⟶ single E, (∀ i, Hom.index g i = some (0 : Fin 1) ↔ p i) ∧
    Nonempty (Hom.multi g ≅ Φ)

namespace IsMultiOn

theorem of_iso (h : IsMultiOn p Φ) (e : Φ ≅ Ψ) : IsMultiOn p Ψ := by
  obtain ⟨g, hg, ⟨i⟩⟩ := h
  exact ⟨g, hg, ⟨i ≪≫ e⟩⟩

theorem congr (h : IsMultiOn p Φ) {q : Fin A.1 → Prop} (hpq : ∀ i, p i ↔ q i) : IsMultiOn q Φ := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨g, fun i => (hg i).trans (hpq i), e⟩

/-- A functor of some members is isomorphic to a functor of their product. -/
theorem exists_iso_comap (h : IsMultiOn p Φ) :
    ∃ G : (∀ i : {i : Fin A.1 // p i}, A.cat i.1) ⥤ E.carrier,
      Nonempty (Pi.comap (fun i => A.cat i) Subtype.val ⋙ G ≅ Φ) := by
  obtain ⟨g, hg, ⟨e⟩⟩ := h
  obtain ⟨G, -, hGeq⟩ := exists_coord g rfl (0 : Fin 1)
  let r : {i : Fin A.1 // Hom.index g i = some (0 : Fin 1)} → {i : Fin A.1 // p i} :=
    fun i => ⟨i.1, (hg i.1).1 i.2⟩
  exact ⟨Pi.comap (fun i : {i : Fin A.1 // p i} => A.cat i.1) r ⋙ G,
    ⟨eqToIso hGeq.symm ≪≫ e⟩⟩

theorem map_comap_congr (G : (∀ i : {i : Fin A.1 // p i}, A.cat i.1) ⥤ E.carrier)
    (e : Pi.comap (fun i => A.cat i) Subtype.val ⋙ G ≅ Φ) {x y : A.total} (u : x ⟶ y) :
    Φ.map u = e.inv.app x ≫
      G.map ((Pi.comap (fun i => A.cat i) (Subtype.val (p := p))).map u) ≫ e.hom.app y :=
  (NatIso.naturality_1 e u).symm

/-- A functor of some members only sees these members of a morphism. -/
theorem map_eq (h : IsMultiOn p Φ) {x y : A.total} (u v : x ⟶ y) (huv : ∀ i, p i → u i = v i) :
    Φ.map u = Φ.map v := by
  obtain ⟨G, ⟨e⟩⟩ := h.exists_iso_comap
  rw [map_comap_congr G e u, map_comap_congr G e v]
  exact congrArg (fun t => e.inv.app x ≫ G.map t ≫ e.hom.app y)
    (funext fun i : {i : Fin A.1 // p i} => huv i.1 i.2)

/-- A functor of some members inverts the morphisms that are invertible at these members. -/
theorem isIso_map (h : IsMultiOn p Φ) {x y : A.total} (u : x ⟶ y)
    (hu : ∀ i, p i → IsIso (u i)) : IsIso (Φ.map u) := by
  obtain ⟨G, ⟨e⟩⟩ := h.exists_iso_comap
  have : IsIso ((Pi.comap (fun i => A.cat i) (Subtype.val (p := p))).map u) :=
    (isIso_pi_iff _).2 fun i => hu i.1 i.2
  rw [map_comap_congr G e u]
  infer_instance

/-- In a member with the property the functor is cocontinuous and linear. -/
theorem isCocontinuousLinear_single (h : IsMultiOn p Φ) {i : Fin A.1} (hi : p i) (x : A.total) :
    Canon.IsCocontinuousLinear k (PrTensor.single x i ⋙ Φ) := by
  obtain ⟨g, hg, ⟨e⟩⟩ := h
  obtain ⟨h₁, h₂, h₃⟩ := Hom.additive_linear_preservesColimits_single_comp g ((hg i).2 hi) x
  exact isCocontinuousLinear_of_iso (Functor.isoWhiskerLeft (PrTensor.single x i) e)
    ⟨h₁, h₂, h₃⟩

/-- A functor of all the members is cocontinuous and linear in each. -/
theorem isCocontinuousMultilinear (h : IsMultiOn p Φ) (hp : ∀ i, p i) :
    IsCocontinuousMultilinear k Φ := by
  obtain ⟨g, hg, ⟨e⟩⟩ := h
  exact IsCocontinuousMultilinear.of_iso k e
    (Hom.isCocontinuousMultilinear_multi g fun i => (hg i).2 (hp i))

/-- Composition with a morphism of families. -/
theorem comp (h : IsMultiOn p Φ) (g' : A' ⟶ A) {q : Fin A'.1 → Prop}
    (hq : ∀ i, q i ↔ ∃ j, Hom.index g' i = some j ∧ p j) :
    IsMultiOn q (Hom.functor g' ⋙ Φ) := by
  obtain ⟨g, hg, ⟨e⟩⟩ := h
  refine ⟨g' ≫ g, fun i => ?_, ⟨Functor.isoWhiskerLeft (Hom.functor g') e⟩⟩
  rw [hq i, Hom.index_comp, Option.bind_eq_some_iff]
  exact exists_congr fun j => and_congr_right fun _ => hg j

/-- Composition with a cocontinuous linear functor. -/
theorem comp_functor (h : IsMultiOn p Φ) (L : E.carrier ⥤ E'.carrier)
    (hL : Canon.IsCocontinuousLinear k L) : IsMultiOn p (Φ ⋙ L) := by
  obtain ⟨g, hg, ⟨e⟩⟩ := h
  let l : single E ⟶ single E' := Hom.ofFunctor L ⟨hL.additive, hL.linear, hL.preservesColimits⟩
  refine ⟨g ≫ l, fun i => ?_, ⟨Functor.isoWhiskerRight e L⟩⟩
  rw [Hom.index_comp, Option.bind_eq_some_iff, ← hg i]
  exact ⟨fun ⟨j, hj, _⟩ => hj.trans (congrArg some (Subsingleton.elim j 0)), fun hi => ⟨0, hi, rfl⟩⟩

end IsMultiOn

/-- A coordinate of a morphism of families is a functor of the members sent to it. -/
theorem isMultiOn_coord (g : A ⟶ T) (j : Fin T.1) :
    IsMultiOn (fun i => Hom.index g i = some j)
      (Hom.functor g ⋙ Pi.eval (fun j => T.cat j) j) := by
  refine ⟨g ≫ Hom.proj T j, fun i => ?_, ⟨Iso.refl _⟩⟩
  rw [Hom.index_comp, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨l, hl, h⟩
    by_cases hlj : l = j
    · exact hlj ▸ hl
    · rw [Hom.index_proj, if_neg hlj] at h
      exact absurd h.symm (Option.some_ne_none _)
  · exact fun h => ⟨j, h, (Hom.index_proj T j j).trans (if_pos rfl)⟩

/-- A functor to a product whose coordinates are functors of the members sent to them is the
functor of a morphism of families, up to isomorphism. -/
theorem exists_iso_functor (α : Fin A.1 → Option (Fin T.1)) (F : A.total ⥤ T.total)
    (h : ∀ j, IsMultiOn (fun i => α i = some j) (F ⋙ Pi.eval (fun j => T.cat j) j)) :
    ∃ g : A ⟶ T, Hom.index g = α ∧ Nonempty (Hom.functor g ≅ F) := by
  choose g hg e using h
  have key : ∀ j, ∃ G : (∀ i : {i : Fin A.1 // α i = some j}, A.cat i.1) ⥤ T.cat j,
      IsCocontinuousMultilinear k G ∧ Nonempty
        (Pi.comap (fun i => A.cat i) Subtype.val ⋙ G ≅ F ⋙ Pi.eval (fun j => T.cat j) j) :=
    fun j => by
    obtain ⟨G, hG, hGeq⟩ := exists_coord (g j) rfl (0 : Fin 1)
    have hs : (fun i => Hom.index (g j) i = some (0 : Fin 1)) = fun i => α i = some j :=
      funext fun i => propext (hg j i)
    obtain ⟨e⟩ := e j
    have hG' : ∃ G : (∀ i : {i : Fin A.1 // Hom.index (g j) i = some (0 : Fin 1)}, A.cat i.1) ⥤
        T.cat j, IsCocontinuousMultilinear k G ∧ Nonempty
          (Pi.comap (fun i => A.cat i) Subtype.val ⋙ G ≅ F ⋙ Pi.eval (fun j => T.cat j) j) :=
      ⟨G, hG, ⟨eqToIso hGeq.symm ≪≫ e⟩⟩
    exact transport_prop hs hG'
  choose G hG hGe using key
  exact ⟨Hom.mk' α G hG, rfl, ⟨NatIso.pi' fun j => (hGe j).some⟩⟩
where
  transport_prop {p q : Fin A.1 → Prop} [DecidableEq {i // p i}] [DecidableEq {i // q i}]
      {E : Pr.{w, w, w + 1} k} {F : A.total ⥤ E.carrier} (h : p = q)
      (H : ∃ G : (∀ i : {i : Fin A.1 // p i}, A.cat i.1) ⥤ E.carrier,
        IsCocontinuousMultilinear k G ∧
          Nonempty (Pi.comap (fun i => A.cat i) Subtype.val ⋙ G ≅ F)) :
      ∃ G : (∀ i : {i : Fin A.1 // q i}, A.cat i.1) ⥤ E.carrier,
        IsCocontinuousMultilinear k G ∧
          Nonempty (Pi.comap (fun i => A.cat i) Subtype.val ⋙ G ≅ F) := by
    subst h
    convert H

/-- Every functor to a zero category is a functor of any of the members. -/
theorem isMultiOn_of_subsingleton (hE : Subsingleton E.carrier)
    (hE' : ∀ x y : E.carrier, Subsingleton (x ⟶ y)) (p : Fin A.1 → Prop)
    (Φ : A.total ⥤ E.carrier) : IsMultiOn p Φ := by
  classical
  let α : Fin A.1 → Option (Fin 1) := fun i => if p i then some 0 else none
  obtain ⟨x⟩ := nonempty_carrier E
  let G : ∀ j : Fin 1, (∀ i : {i : Fin A.1 // α i = some j}, A.cat i.1) ⥤ E.carrier :=
    fun _ => (Functor.const _).obj x
  have hG : ∀ j, IsCocontinuousMultilinear k (G j) := fun j i y =>
    ⟨⟨fun {_ _ _ _} => (hE' _ _).elim _ _⟩, ⟨fun {_ _} _ _ => (hE' _ _).elim _ _⟩,
      ⟨fun {_ _} => ⟨fun {K} => ⟨fun {c} _ => ⟨{
        desc := fun t => eqToHom (hE.elim _ _)
        fac := fun _ _ => (hE' _ _).elim _ _
        uniq := fun _ _ _ => (hE' _ _).elim _ _ }⟩⟩⟩⟩⟩
  refine ⟨Hom.mk' (Y := single E) α G hG, fun i => ?_,
    ⟨eqToIso (CategoryTheory.Functor.ext (fun _ => hE.elim _ _)
      fun _ _ _ => (hE' _ _).elim _ _)⟩⟩
  change α i = some 0 ↔ p i
  by_cases hi : p i <;> simp [α, hi]

end FactorizationHomology.Bridge

end
