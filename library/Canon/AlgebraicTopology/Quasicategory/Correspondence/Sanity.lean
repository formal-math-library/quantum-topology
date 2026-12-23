import Canon.AlgebraicTopology.Quasicategory.Correspondence
import Canon.AlgebraicTopology.Quasicategory.SimplicialTools
import Canon.AlgebraicTopology.SimplicialCategory.DwyerKan.Sanity

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Limits Opposite

namespace CategoryTheory

section Profunctor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- The distributor `M_F` of a functor `F : C ⥤ D` (Mathlib's `F.toProfunctorRev`) is
`M_F(c, d) = Hom_D(F c, d)`, with `C` acting by precomposition with `F f` and `D` by
postcomposition.
Catalogue: ht-def-profunctor. -/
theorem Distributor.toProfunctorRev_actions (F : C ⥤ D) {c c' : C} {d d' : D} (f : c' ⟶ c)
    (g : d ⟶ d') (φ : F.obj c ⟶ d) :
    ((F.toProfunctorRev : Distributor C D).obj d).map f.op φ = F.map f ≫ φ ∧
      ((F.toProfunctorRev : Distributor C D).map g).app (op c) φ = φ ≫ g :=
  ⟨rfl, rfl⟩

/-- The distributor of the identity functor of `C` is the hom-functor `Hom_C : Cᵒᵖ × C → Set`
(Mathlib's `Profunctor.id`).
Catalogue: ht-def-profunctor. -/
theorem Distributor.toProfunctorRev_id :
    Nonempty (((𝟭 C).toProfunctorRev : Distributor C C) ≅ Profunctor.id) :=
  ⟨NatIso.ofComponents (fun X => NatIso.ofComponents (fun Y => Iso.refl _))⟩

/-- For the functor `F : [1] ⥤ [1]` constant at `1`, `M_F(c, d) = Hom(F c, d) = Hom(1, d)` is
inhabited exactly when `d = 1`, whatever `c` is: the set depends on `F c`, not on `c`, and on
the target `d` of an arrow out of `F c`, not on the source of an arrow into `F c`.
Catalogue: ht-con-representable-profunctor. -/
theorem Distributor.toProfunctorRev_const_one_nonempty_iff :
    ∀ c d : Fin 2,
      Nonempty (((((Functor.const (Fin 2)).obj (1 : Fin 2)).toProfunctorRev :
        Distributor (Fin 2) (Fin 2)).obj d).obj (op c)) ↔ d = 1 := by
  intro c d
  constructor
  · rintro ⟨f⟩
    exact le_antisymm (Fin.le_last d) (leOfHom f)
  · rintro rfl
    exact ⟨𝟙 _⟩

/-- For the functor `F : [1] ⥤ [1]` constant at `0`, every `M_F(c, d) = Hom(0, d)` is
inhabited, `M_F(1, 0)` among them, though `Hom(1, 0)` is empty.
Catalogue: ht-con-representable-profunctor. -/
theorem Distributor.toProfunctorRev_const_zero_nonempty :
    ∀ c d : Fin 2,
      Nonempty (((((Functor.const (Fin 2)).obj (0 : Fin 2)).toProfunctorRev :
        Distributor (Fin 2) (Fin 2)).obj d).obj (op c)) :=
  fun _ d => ⟨homOfLE (Fin.zero_le d)⟩

end Profunctor

section Comp

variable {C : Type u₁} [Category.{v₁} C] {D : Type w} [Category.{w} D]
  {E : Type u₃} [Category.{v₃} E]

/-- Elements `m ∈ M(c, d)` and `n ∈ N(d, e)` give an element of `(N ∘ M)(c, e)`.
Catalogue: ht-con-composition-of-profunctors. -/
theorem Distributor.nonempty_comp (M : Distributor.{w} C D) (N : Distributor.{w} D E) {c : C}
    {d : D} {e : E} (m : (M.obj d).obj (op c)) (n : (N.obj e).obj (op d)) :
    Nonempty (((M.comp N).obj e).obj (op c)) :=
  ⟨(((coend.ι _ d : _ ⟶ M.comp N).app e).app (op c)) (m, n)⟩

/-- If `N(d, e)` is empty for every `d`, then `(N ∘ M)(c, e)` is empty; in particular the
composite through an empty category is empty.
Catalogue: ht-con-composition-of-profunctors. -/
theorem Distributor.isEmpty_comp (M : Distributor.{w} C D) (N : Distributor.{w} D E) (c : C)
    (e : E) (h : ∀ d : D, IsEmpty ((N.obj e).obj (op d))) :
    IsEmpty (((M.comp N).obj e).obj (op c)) := by
  let K₀ : E ⥤ Type w :=
    { obj := fun e' => {_u : PUnit.{w + 1} // ∃ d : D, Nonempty ((N.obj e').obj (op d))}
      map := fun g => TypeCat.ofHom fun x => ⟨x.1, x.2.imp fun _ ⟨n⟩ => ⟨(N.map g).app _ n⟩⟩ }
  let φ : M.comp N ⟶ K₀ ⋙ Functor.const Cᵒᵖ := coend.desc
    (fun d => { app := fun e' => { app := fun _ => TypeCat.ofHom fun x => ⟨PUnit.unit, d, ⟨x.2⟩⟩
                                   naturality := by intros; ext; rfl }
                naturality := by intros; ext; rfl })
    (by intros; ext; rfl)
  exact ⟨fun x => by
    obtain ⟨d, ⟨n⟩⟩ := ((φ.app e).app (op c) x).2
    exact (h d).elim n⟩

end Comp

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]

/-- In a correspondence from `C` to `D` there is no morphism from an object of `D` to an object
of `C` (the projection to `[1]` would give `1 ≤ 0`).
Catalogue: ht-def-correspondence-collage-of-a-profunctor. -/
theorem Correspondence.isEmpty_hom_inr_inl (M : Correspondence C D) (c : C) (d : D) :
    IsEmpty (M.inr.obj d ⟶ M.inl.obj c) :=
  ⟨fun f => by
    have h := leOfHom (M.p.map f)
    rw [M.inr_p, M.inl_p] at h
    exact absurd h (by decide)⟩

/-- `C` is a full subcategory of a correspondence: `Hom_C(c, c') ≅ Hom_M(c, c')`.
Catalogue: ht-def-correspondence-collage-of-a-profunctor. -/
theorem Correspondence.bijective_inl_map (M : Correspondence C D) (c c' : C) :
    Function.Bijective (M.inl.map : (c ⟶ c') → _) :=
  have := M.full_inl
  have := M.faithful_inl
  ⟨M.inl.map_injective, M.inl.map_surjective⟩

/-- Every object of a correspondence is isomorphic to an object of `C` or to one of `D`.
Catalogue: ht-def-correspondence-collage-of-a-profunctor. -/
theorem Correspondence.exists_iso_inl_or_inr (M : Correspondence C D) (x : M.carrier) :
    (∃ c, Nonempty (M.inl.obj c ≅ x)) ∨ ∃ d, Nonempty (M.inr.obj d ≅ x) := by
  by_cases h : M.p.obj x = 0
  · exact .inl ((M.exists_inl x h).imp fun _ hc => ⟨eqToIso hc⟩)
  · exact .inr ((M.exists_inr x ((by decide : ∀ i : Fin 2, i ≠ 0 → i = 1) _ h)).imp
      fun _ hd => ⟨eqToIso hd⟩)

/-- `Sum.elim M.inl.obj M.inr.obj` is bijective as soon as `inl`, `inr` are injective on
objects and their images fill the fibres over `0` and `1`. -/
theorem Correspondence.bijective_sum_elim_obj_of (M : Correspondence C D)
    (hl : Function.Injective M.inl.obj) (hr : Function.Injective M.inr.obj)
    (el : ∀ x, M.p.obj x = 0 → ∃ c, M.inl.obj c = x)
    (er : ∀ x, M.p.obj x = 1 → ∃ d, M.inr.obj d = x) :
    Function.Bijective (Sum.elim M.inl.obj M.inr.obj) := by
  refine ⟨?_, fun x => ?_⟩
  · rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (hl h)
    · exact absurd ((M.inl_p a).symm.trans ((congrArg M.p.obj h).trans (M.inr_p b)))
        Fin.zero_ne_one'
    · exact absurd ((M.inl_p b).symm.trans ((congrArg M.p.obj h).symm.trans (M.inr_p a)))
        Fin.zero_ne_one'
    · exact congrArg Sum.inr (hr h)
  · by_cases h : M.p.obj x = 0
    · obtain ⟨c, hc⟩ := el x h
      exact ⟨.inl c, hc⟩
    · obtain ⟨d, hd⟩ := er x ((by decide : ∀ i : Fin 2, i ≠ 0 → i = 1) _ h)
      exact ⟨.inr d, hd⟩

/-- The objects of a correspondence are exactly those of `C` and of `D`, each once: `C = p⁻¹{0}`
and `D = p⁻¹{1}` on objects.
Catalogue: ht-def-correspondence-collage-of-a-profunctor. -/
theorem Correspondence.bijective_sum_elim_obj (M : Correspondence C D) :
    Function.Bijective (Sum.elim M.inl.obj M.inr.obj) :=
  M.bijective_sum_elim_obj_of M.inl_obj_injective M.inr_obj_injective M.exists_inl M.exists_inr

/-- Every correspondence from `[1] = {0 < 1}` to itself has exactly four objects: no copy of an
object of `C` or `D` beside it.
Catalogue: ht-def-correspondence-collage-of-a-profunctor. -/
theorem Correspondence.natCard_carrier_finTwo (M : Correspondence (Fin 2) (Fin 2)) :
    Nat.card M.carrier = 4 :=
  (Nat.card_congr ((Equiv.ofBijective _ (M.bijective_sum_elim_obj_of M.inl_obj_injective
    M.inr_obj_injective M.exists_inl M.exists_inr)).symm.trans finSumFinEquiv)).trans
    (Nat.card_fin 4)

/-- Every correspondence between two copies of the contractible groupoid on two objects has
exactly four objects: its two objects over `0` are not merged.
Catalogue: ht-def-correspondence-collage-of-a-profunctor. -/
theorem Correspondence.natCard_carrier_codiscreteFinTwo
    (M : Correspondence (Codiscrete (Fin 2)) (Codiscrete (Fin 2))) : Nat.card M.carrier = 4 :=
  (Nat.card_congr ((Equiv.ofBijective _ (M.bijective_sum_elim_obj_of M.inl_obj_injective
    M.inr_obj_injective M.exists_inl M.exists_inr)).symm.trans
    ((Equiv.sumCongr ⟨Codiscrete.as, Codiscrete.mk, fun _ => rfl, fun _ => rfl⟩
      ⟨Codiscrete.as, Codiscrete.mk, fun _ => rfl, fun _ => rfl⟩).trans finSumFinEquiv))).trans
    (Nat.card_fin 4)

/-- The distributor of the collage of `P` is `P`: `Hom_{M̄}(c, d) = P(c, d)`, naturally.
Catalogue: ht-con-distributor-associated-to-a-correspondence. -/
theorem Distributor.collage_distributor (P : Distributor.{v} C D) :
    Nonempty (P.collage.distributor ≅ P) :=
  ⟨NatIso.ofComponents (fun d => NatIso.ofComponents (fun c => Iso.refl _)
    (by intros; rfl)) (by intros; rfl)⟩

/-- In the collage of `P`, `c ∈ C` has a morphism to `d ∈ D` exactly when `P(c, d) ≠ ∅`.
Catalogue: ht-con-collage-of-a-profunctor. -/
theorem Distributor.nonempty_collage_hom_iff (P : Distributor.{v} C D) (c : C) (d : D) :
    Nonempty (P.collage.inl.obj c ⟶ P.collage.inr.obj d) ↔ Nonempty ((P.obj d).obj (op c)) :=
  Iff.rfl

/-- In the collage, precomposing `m ∈ P(c, d)` with `f : c' ⟶ c` of `C` is the action
`P(f, d) m` of `C` on `P`.
Catalogue: ht-con-collage-of-a-profunctor. -/
theorem Distributor.collage_inl_map_comp (P : Distributor.{v} C D) {c c' : C} {d : D}
    (f : c' ⟶ c) (m : P.collage.inl.obj c ⟶ P.collage.inr.obj d) :
    P.collage.inl.map f ≫ m = (P.obj d).map f.op m :=
  rfl

section CollageId

variable (C)
open Distributor.Collage

/-- Objects of the collage of `Hom_C` to `C × [1]`, `c ↦ (c, 0)` and `d ↦ (d, 1)`. -/
def Distributor.collageIdToProdObj :
    Distributor.Collage (C := C) (D := C) Profunctor.id.{v} → C × Fin 2
  | inl c => (c, 0)
  | inr d => (d, 1)

/-- The functor from the collage of `Hom_C` to `C × [1]`; a mixed morphism `m : c ⟶ d`
goes to `(m, 0 ≤ 1)`. -/
def Distributor.collageIdToProd :
    Distributor.Collage (C := C) (D := C) Profunctor.id.{v} ⥤ C × Fin 2 where
  obj := Distributor.collageIdToProdObj C
  map {X Y} f := match X, Y, f with
    | inl _, inl _, f => (f, 𝟙 _)
    | inl _, inr _, m => (m, homOfLE (Fin.zero_le _))
    | inr _, inr _, f => (f, 𝟙 _)
    | inr _, inl _, f => PEmpty.elim f
  map_id := by rintro (c | d) <;> rfl
  map_comp := by
    rintro (a | a) (b | b) (c | c) f g <;>
      first | exact PEmpty.elim f | exact PEmpty.elim g |
        exact Prod.hom_ext rfl (Subsingleton.elim _ _)

/-- The collage of the hom-distributor `Hom_C` (Mathlib's `Profunctor.id`) is isomorphic to
`C × [1]` over `[1]`: the functor `c ↦ (c, 0)`, `d ↦ (d, 1)` commutes with the projections to
`[1]`, is fully faithful and is bijective on objects.
Catalogue: ht-con-collage-of-a-profunctor. -/
theorem Distributor.collage_id_iso_prod :
    Distributor.collageIdToProd C ⋙ Prod.snd C (Fin 2) =
        (Distributor.collage (C := C) (D := C) Profunctor.id.{v}).p ∧
      (Distributor.collageIdToProd C).Full ∧ (Distributor.collageIdToProd C).Faithful ∧
      Function.Bijective (Distributor.collageIdToProd C).obj := by
  refine ⟨Functor.ext (fun X => by cases X <;> rfl) (fun _ _ _ => Subsingleton.elim _ _),
    ⟨fun {X Y} g => ?_⟩, ⟨fun {X Y} f f' h => ?_⟩, ⟨?_, ?_⟩⟩
  · cases X <;> cases Y
    · exact ⟨g.1, Prod.hom_ext rfl (Subsingleton.elim _ _)⟩
    · exact ⟨g.1, Prod.hom_ext rfl (Subsingleton.elim _ _)⟩
    · exact absurd (leOfHom g.2 : (1 : Fin 2) ≤ 0) (by decide)
    · exact ⟨g.1, Prod.hom_ext rfl (Subsingleton.elim _ _)⟩
  · cases X <;> cases Y
    · exact congrArg _root_.Prod.fst h
    · exact congrArg _root_.Prod.fst h
    · exact PEmpty.elim f
    · exact congrArg _root_.Prod.fst h
  · rintro (a | a) (b | b) h
    · exact congrArg _ (congrArg _root_.Prod.fst h)
    · exact (Fin.zero_ne_one' (congrArg _root_.Prod.snd h)).elim
    · exact (Fin.zero_ne_one' (congrArg _root_.Prod.snd h).symm).elim
    · exact congrArg _ (congrArg _root_.Prod.fst h)
  · rintro ⟨c, i⟩
    rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl
    exacts [⟨inl c, rfl⟩, ⟨inr c, rfl⟩]

end CollageId

section Glue

variable {C D E : Type v} [SmallCategory C] [SmallCategory D] [SmallCategory E]

/-- In `M ⊔_D N` the two copies of each object of `D` are identified.
Catalogue: ht-def-composition-of-correspondences-gluing-of-spans. -/
theorem Correspondence.glue_inl_inr (M : Correspondence C D) (N : Correspondence D E) (d : D) :
    (pushout.inl M.inr.toCatHom N.inl.toCatHom).toFunctor.obj (M.inr.obj d) =
      (pushout.inr M.inr.toCatHom N.inl.toCatHom).toFunctor.obj (N.inl.obj d) :=
  congrArg (fun F : Cat.of D ⟶ _ => F.toFunctor.obj d)
    (pushout.condition (f := M.inr.toCatHom) (g := N.inl.toCatHom))

/-- In `M ⊔_D N ⥤ [2]`, the objects of `C` lie over `0`.
Catalogue: ht-def-composition-of-correspondences-gluing-of-spans. -/
theorem Correspondence.glueProj_inl (M : Correspondence C D) (N : Correspondence D E) (c : C) :
    (M.glueProj N).toFunctor.obj
      ((pushout.inl M.inr.toCatHom N.inl.toCatHom).toFunctor.obj (M.inl.obj c)) = ULift.up 0 := by
  show (pushout.inl _ _ ≫ M.glueProj N).toFunctor.obj (M.inl.obj c) = _
  rw [Correspondence.glueProj, pushout.inl_desc]
  exact congrArg ULift.up (congrArg Fin.castSucc (M.inl_p c))

/-- In `M ⊔_D N ⥤ [2]`, the objects of `E` lie over `2`.
Catalogue: ht-def-composition-of-correspondences-gluing-of-spans. -/
theorem Correspondence.glueProj_inr (M : Correspondence C D) (N : Correspondence D E) (e : E) :
    (M.glueProj N).toFunctor.obj
      ((pushout.inr M.inr.toCatHom N.inl.toCatHom).toFunctor.obj (N.inr.obj e)) = ULift.up 2 := by
  show (pushout.inr _ _ ≫ M.glueProj N).toFunctor.obj (N.inr.obj e) = _
  rw [Correspondence.glueProj, pushout.inr_desc]
  exact congrArg ULift.up (congrArg Fin.succ (N.inr_p e))

end Glue

/-- The identity correspondence of the poset `[1] = {0 < 1}`: the collage of its hom-distributor
`Hom_{[1]}` (Mathlib's `Profunctor.id`), the square `[1] × [1]` over `[1]`. Lurie, Higher
Algebra, §B.3 (p. 1493–1494): the collage of a distributor is a correspondence.
Catalogue: ht-def-correspondence-collage-of-a-profunctor. -/
def Correspondence.idCollageFinTwo : Correspondence (Fin 2) (Fin 2) :=
  Distributor.collage (Profunctor.id : Distributor.{0} (Fin 2) (Fin 2))

/-- The identity correspondence of `[1]` is not degenerate: it has a mixed morphism from
`0 ∈ C` to `1 ∈ D` (the element `0 ≤ 1` of `Hom_{[1]}(0, 1)`).
Catalogue: ht-def-correspondence-collage-of-a-profunctor. -/
theorem Correspondence.idCollageFinTwo_nonempty_hom :
    Nonempty (idCollageFinTwo.inl.obj 0 ⟶ idCollageFinTwo.inr.obj 1) :=
  ⟨(homOfLE (Fin.zero_le _) : (0 : Fin 2) ⟶ 1)⟩

/-- The distributor of the identity correspondence of `[1]` is `Hom_{[1]}`: its value at
`(1, 0)` is empty and its value at `(0, 1)` is a singleton.
Catalogue: ht-con-distributor-associated-to-a-correspondence. -/
theorem Correspondence.idCollageFinTwo_distributor :
    IsEmpty ((idCollageFinTwo.distributor.obj 0).obj (op 1)) ∧
      Nonempty (Unique ((idCollageFinTwo.distributor.obj 1).obj (op 0))) :=
  ⟨⟨fun f => absurd (leOfHom (f : (1 : Fin 2) ⟶ 0)) (by decide)⟩,
    ⟨{ default := (homOfLE (Fin.zero_le _) : (0 : Fin 2) ⟶ 1)
       uniq := fun _ => Subsingleton.elim (α := (0 : Fin 2) ⟶ 1) _ _ }⟩⟩

/-- A distributor from `[1] = {0 < 1}` to a point is contravariant in its first variable: if
`P(1, d)` is inhabited, so is `P(0, d)`, by the action of `0 ⟶ 1` of `[1]`.
Catalogue: ht-def-profunctor. -/
theorem Distributor.nonempty_zero_of_nonempty_one :
    ∀ (P : Distributor.{0} (Fin 2) (Fin 1)) (d : Fin 1),
      Nonempty ((P.obj d).obj (op 1)) → Nonempty ((P.obj d).obj (op 0)) :=
  fun P d ⟨x⟩ => ⟨(P.obj d).map (homOfLE (Fin.zero_le _) : (0 : Fin 2) ⟶ 1).op x⟩

/-- The representable distributor `Hom_{[1]}(−, 0)` from `[1]` to a point is inhabited at
`(0, d)` and empty at `(1, d)`: the implication `P(1, d) ≠ ∅ → P(0, d) ≠ ∅` has no converse.
Catalogue: ht-def-profunctor. -/
theorem Distributor.exists_nonempty_zero_isEmpty_one :
    ∃ P : Distributor.{0} (Fin 2) (Fin 1),
      Nonempty ((P.obj 0).obj (op 0)) ∧ IsEmpty ((P.obj 0).obj (op 1)) :=
  ⟨(Functor.const (Fin 1)).obj (yoneda.obj (0 : Fin 2)), ⟨(𝟙 0 : (0 : Fin 2) ⟶ 0)⟩,
    ⟨fun f => absurd (leOfHom (f : (1 : Fin 2) ⟶ 0)) (by decide)⟩⟩

/-- A distributor from a point to `[1] = {0 < 1}` is covariant in its second variable: if
`P(c, 0)` is inhabited, so is `P(c, 1)`, by the action of `0 ⟶ 1` of `[1]`.
Catalogue: ht-def-profunctor. -/
theorem Distributor.nonempty_one_of_nonempty_zero :
    ∀ (P : Distributor.{0} (Fin 1) (Fin 2)) (c : Fin 1),
      Nonempty ((P.obj 0).obj (op c)) → Nonempty ((P.obj 1).obj (op c)) :=
  fun P c ⟨x⟩ => ⟨(P.map (homOfLE (Fin.zero_le _) : (0 : Fin 2) ⟶ 1)).app (op c) x⟩

/-- `M ⊔_D N` is glued along `D`: for `M = N` the collage of `Hom_{[1]}` (the square
`[1] × [1]` over `[1]`), `M ⊔_D N` has a morphism from an object over `0` to an object over `2`:
`0 ⟶ 1` in `M`, then `1 ⟶ 1` in `N`, through the common object `1` of `D`.
Catalogue: ht-def-composition-of-correspondences-gluing-of-spans. -/
theorem Correspondence.glue_collageId_exists_hom_zero_two :
    (let M := Distributor.collage (Profunctor.id : Distributor.{0} (Fin 2) (Fin 2))
     ∃ x y : M.glue M, (M.glueProj M).toFunctor.obj x = ULift.up 0 ∧
       (M.glueProj M).toFunctor.obj y = ULift.up 2 ∧ Nonempty (x ⟶ y)) := by
  intro M
  exact ⟨(pushout.inl M.inr.toCatHom M.inl.toCatHom).toFunctor.obj (M.inl.obj 0),
    (pushout.inr M.inr.toCatHom M.inl.toCatHom).toFunctor.obj (M.inr.obj 1),
    Correspondence.glueProj_inl M M 0, Correspondence.glueProj_inr M M 1,
    ⟨(pushout.inl M.inr.toCatHom M.inl.toCatHom).toFunctor.map
        (homOfLE (Fin.zero_le _) : (0 : Fin 2) ⟶ 1) ≫
      eqToHom (Correspondence.glue_inl_inr M M 1) ≫
      (pushout.inr M.inr.toCatHom M.inl.toCatHom).toFunctor.map (𝟙 (1 : Fin 2))⟩⟩

end CategoryTheory

open Simplicial

namespace SSet

/-- The empty simplicial set. -/
def correspondenceEmptySSet : SSet.{u} := (Functor.const _).obj PEmpty

/-- `C[a] ⋙ C[b]` is the identity between any rigidifications when `a ≫ b = 𝟙`. -/
theorem rigidification_map_comp_map {A B : SSet.{u}} (a : A ⟶ B) (b : B ⟶ A) (hab : a ≫ b = 𝟙 A)
    (R : Rigidification A) (S : Rigidification B) :
    (Rigidification.map a R S).comp SSet.{u} (Rigidification.map b S R) =
      EnrichedFunctor.id SSet.{u} R.carrier :=
  (R.uniq R.unit _ fun n σ => by
    change EnrichedFunctor.comp SSet.{u} (EnrichedFunctor.comp SSet.{u} (R.unit.app n σ)
      (R.desc (a ≫ S.unit))) (Rigidification.map b S R) = _
    rw [R.fac]
    change EnrichedFunctor.comp SSet.{u} (S.unit.app n (a.app n σ)) (S.desc (b ≫ R.unit)) = _
    rw [S.fac]
    change R.unit.app n (b.app n (a.app n σ)) = R.unit.app n σ
    exact congrArg (fun x => R.unit.app n x) (congrArg (fun φ : A ⟶ A => φ.app n σ) hab)).trans
    (R.uniq R.unit _ fun _ _ => rfl).symm

/-- An isomorphism of simplicial sets is a categorical equivalence. -/
theorem isWeakCategoricalEquivalence_of_isIso {A B : SSet.{u}} (i : A ⟶ B) [IsIso i] :
    IsWeakCategoricalEquivalence i :=
  DwyerKanSanity.isDwyerKanEquivalence_of_inverse _ (Rigidification.map (inv i) _ _)
    (rigidification_map_comp_map i (inv i) (IsIso.hom_inv_id i) _ _)
    (rigidification_map_comp_map (inv i) i (IsIso.inv_hom_id i) _ _)

/-- The horn inclusion `Λ²₁ ↪ Δ²` is not flat: it is not an inner fibration (a lift in the square
`Λ²₁ = Λ²₁`, `Δ² = Δ²` would put the nondegenerate 2-simplex in the horn).
Catalogue: ht-def-flat-inner-fibration. -/
theorem not_isFlatOverTwoSimplex_horn :
    ¬ IsFlatOverTwoSimplex (Λ[2, 1].ι : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2]) := by
  rintro ⟨h, -⟩
  have := h _ (horn_ι_mem_innerHornInclusions (by decide : (0 : Fin 3) < 1) (by decide))
  have sq : CommSq (𝟙 _) Λ[2, 1].ι Λ[2, 1].ι (𝟙 _) := ⟨by simp⟩
  let x : (Δ[2] : SSet.{u}) _⦋2⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  have hx : (sq.lift.app _ x).1 = x := congrArg (fun f => f.app _ x) sq.fac_right
  obtain ⟨j, -, hj⟩ := (mem_horn_iff_notMem_range x 1).1 (hx ▸ (sq.lift.app _ x).2)
  exact hj ⟨j, rfl⟩

/-- An inner fibration `X ⟶ Δ²` factoring through `Λ²₁` is flat: `X ×_{Δ²} Λ²₁ ↪ X` is an
isomorphism, hence a categorical equivalence.
Catalogue: ht-def-flat-inner-fibration. -/
theorem isFlatOverTwoSimplex_comp_horn {X : SSet.{u}} (q : X ⟶ Λ[2, 1])
    (hq : innerFibrations (q ≫ Λ[2, 1].ι)) : IsFlatOverTwoSimplex (q ≫ Λ[2, 1].ι) := by
  refine ⟨hq, ?_⟩
  have hc : pullback.fst (q ≫ Λ[2, 1].ι) Λ[2, 1].ι ≫ q = pullback.snd _ _ :=
    (cancel_mono Λ[2, 1].ι).1 (by rw [Category.assoc]; exact pullback.condition)
  have w : 𝟙 X ≫ q ≫ Λ[2, 1].ι = q ≫ Λ[2, 1].ι := Category.id_comp _
  have : IsIso (pullback.fst (q ≫ Λ[2, 1].ι) Λ[2, 1].ι) :=
    ⟨⟨pullback.lift (𝟙 X) q w, pullback.hom_ext
      ((Category.assoc _ _ _).trans
        ((congrArg (pullback.fst (q ≫ Λ[2, 1].ι) Λ[2, 1].ι ≫ ·) (pullback.lift_fst _ _ w)).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm)))
      ((Category.assoc _ _ _).trans
        ((congrArg (pullback.fst (q ≫ Λ[2, 1].ι) Λ[2, 1].ι ≫ ·) (pullback.lift_snd _ _ w)).trans
          (hc.trans (Category.id_comp _).symm))), pullback.lift_fst _ _ w⟩⟩
  exact isWeakCategoricalEquivalence_of_isIso _

/-- The identity of the empty simplicial set is a flat inner fibration (it has no 2-simplex to
test).
Catalogue: ht-def-flat-inner-fibration. -/
theorem flatInnerFibrations_id_emptySSet : flatInnerFibrations (𝟙 correspondenceEmptySSet.{u}) :=
  ⟨MorphismProperty.id_mem _ _, fun σ => PEmpty.elim (σ.app _ (stdSimplex.obj₀Equiv.symm 0))⟩

/-- `flatInnerFibrations` (HA B.3.8) is the library's `SSet.IsFlatInnerFibration`: the
pullback of an inner fibration along `σ : Δ² ⟶ S` is again one, so the two definitions agree.
Catalogue: ht-def-flat-inner-fibration. -/
theorem flatInnerFibrations_iff_isFlatInnerFibration {X S : SSet.{u}} (p : X ⟶ S) :
    flatInnerFibrations p ↔ IsFlatInnerFibration p :=
  ⟨fun h => ⟨h.1, fun σ => (h.2 σ).2⟩,
    fun h => ⟨h.1, fun σ => ⟨MorphismProperty.pullback_snd _ _ h.1, h.2 σ⟩⟩⟩

end SSet
