/-
Laws of values on systems of discs carried along maps of systems and functors of values.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Value

/-!
# Comparisons of values on systems of discs

A comparison lies over a map of systems and a functor of the categories of values: isomorphisms of
the values, natural in paths and in the objects, under which the three operations correspond.
Composites built from casts, transports and operations then correspond, so the laws pass from the
families of the source to their images, and back when the functor is faithful.

## Main definitions

* `DiscSystem.Comparison`: the comparisons.
* `DiscSystem.Comparison.Related`: corresponding isomorphisms of values.

## Main results

* `DiscSystem.Comparison.lawsOn_image`: laws at families hold at their images.
* `DiscSystem.Comparison.lawsOn_preimage`: conversely, for a faithful functor.
-/

open CategoryTheory Limits MonoidalCategory Canon DiscConfiguration
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge.DiscSystem

universe uY uZ uA vA uE vE uF vF

variable {S : DiscSystem.{uY}} {T : DiscSystem.{uZ}} {A : Type uA} [Category.{vA} A]
  {E : Type uE} [Category.{vE} E] {E' : Type uF} [Category.{vF} E']

theorem Value.transport_cast (V : Value S A E) {r : ℕ} {x y x' y' : S.Y r} (p : Path x y)
    (p' : Path x' y') (hx : x = x') (hy : y = y') (h : ∀ t, p t = p' t) (X : Fin r → A) :
    (V.transport p X).hom ≫ (V.cast hy rfl).hom =
      (V.cast hx rfl).hom ≫ (V.transport p' X).hom := by
  subst hx hy
  obtain rfl : p = p' := Path.ext (funext h)
  simp [Value.cast]

variable [MonoidalCategory A]

/-- An isomorphism of values over a map of systems and a functor, compatible with the
operations. -/
structure Comparison {V : Value S A E} {V' : Value T A E'} (O : Ops V) (O' : Ops V')
    (φ : Map S T) (Φ : E ⥤ E') where
  /-- The isomorphisms of values. -/
  app : ∀ r, V r ⋙ (Functor.whiskeringRight _ _ _).obj Φ ≅
    FundamentalGroupoid.map (φ.toMap r) ⋙ V' r
  relabel_comm : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)) (e : S.Y r) (X : Fin r → A),
    Φ.map (O.relabelAt τ e X).hom ≫ ((app r).hom.app ⟨e⟩).app X =
      ((app r).hom.app ⟨S.pre (DiscConfiguration.relabel τ) e⟩).app (X ∘ τ) ≫
        (V'.cast (φ.toMap_pre _ e) rfl).hom ≫ (O'.relabelAt τ (φ.toMap r e) X).hom
  fuse_comm : ∀ {r : ℕ} (e : S.Y (r + 1)) (X : Fin (r + 2) → A),
    Φ.map (O.fuseAt e X).hom ≫ ((app (r + 1)).hom.app ⟨e⟩).app ((DiscTuple.merge A r).obj X) =
      ((app (r + 2)).hom.app ⟨S.pre (pair r) e⟩).app X ≫
        (V'.cast (φ.toMap_pre _ e) rfl).hom ≫ (O'.fuseAt (φ.toMap _ e) X).hom
  unit_comm : ∀ {r : ℕ} (e : S.Y (r + 1)) (X : Fin r → A),
    Φ.map (O.unitAt e X).hom ≫ ((app (r + 1)).hom.app ⟨e⟩).app (Fin.cons (𝟙_ A) X) =
      ((app r).hom.app ⟨S.pre (drop r) e⟩).app X ≫
        (V'.cast (φ.toMap_pre _ e) rfl).hom ≫ (O'.unitAt (φ.toMap _ e) X).hom

namespace Comparison

variable {V : Value S A E} {V' : Value T A E'} {O : Ops V} {O' : Ops V'} {φ : Map S T}
  {Φ : E ⥤ E'} (κ : Comparison O O' φ Φ)

/-- The comparison at one family and objects in it. -/
def isoAt {r : ℕ} (e : S.Y r) (X : Fin r → A) :
    Φ.obj (V.obj e X) ≅ V'.obj (φ.toMap r e) X :=
  ((κ.app r).app ⟨e⟩).app X

/-- Isomorphisms of values corresponding under a comparison. -/
def Related {p q : ℕ} {x : S.Y p} {y : S.Y q} {X : Fin p → A} {Y : Fin q → A} {x' : T.Y p}
    {y' : T.Y q} (f : V.obj x X ≅ V.obj y Y) (f' : V'.obj x' X ≅ V'.obj y' Y) : Prop :=
  ∃ (hx : φ.toMap p x = x') (hy : φ.toMap q y = y'),
    Φ.map f.hom ≫ (κ.isoAt y Y).hom ≫ (V'.cast hy rfl).hom =
      (κ.isoAt x X).hom ≫ (V'.cast hx rfl).hom ≫ f'.hom

variable {κ}

section Composites

variable {p q t : ℕ} {x : S.Y p} {y : S.Y q} {z : S.Y t} {X : Fin p → A} {Y : Fin q → A}
  {Z : Fin t → A} {x' : T.Y p} {y' : T.Y q} {z' : T.Y t}

theorem Related.trans {f : V.obj x X ≅ V.obj y Y} {f' : V'.obj x' X ≅ V'.obj y' Y}
    {g : V.obj y Y ≅ V.obj z Z} {g' : V'.obj y' Y ≅ V'.obj z' Z} (hf : κ.Related f f')
    (hg : κ.Related g g') : κ.Related (f ≪≫ g) (f' ≪≫ g') := by
  obtain ⟨hx, hy, e₁⟩ := hf
  obtain ⟨_, hz, e₂⟩ := hg
  refine ⟨hx, hz, ?_⟩
  rw [Iso.trans_hom, Iso.trans_hom, Functor.map_comp, Category.assoc, e₂,
    reassoc_of% e₁]

theorem Related.eq {f g : V.obj x X ≅ V.obj y Y} {f' g' : V'.obj x' X ≅ V'.obj y' Y}
    (hf : κ.Related f f') (hg : κ.Related g g') (h : f = g) : f' = g' := by
  obtain ⟨hx, hy, e₁⟩ := hf
  obtain ⟨_, _, e₂⟩ := hg
  subst h
  exact Iso.ext ((cancel_epi _).1 ((cancel_epi _).1 (e₁.symm.trans e₂)))

theorem Related.eq_of_faithful [Φ.Faithful] {f g : V.obj x X ≅ V.obj y Y}
    {f' g' : V'.obj x' X ≅ V'.obj y' Y} (hf : κ.Related f f') (hg : κ.Related g g')
    (h : f' = g') : f = g := by
  obtain ⟨hx, hy, e₁⟩ := hf
  obtain ⟨_, _, e₂⟩ := hg
  subst h
  exact Iso.ext (Φ.map_injective ((cancel_mono _).1 (e₁.trans e₂.symm)))

end Composites

variable (κ) {r : ℕ}

theorem related_cast {e e' : S.Y r} {X X' : Fin r → A} (he : e = e') (hX : X = X') {x' y' : T.Y r}
    (he' : x' = y') (hx : φ.toMap r e = x') : κ.Related (V.cast he hX) (V'.cast he' hX) := by
  subst he hX he' hx
  exact ⟨rfl, rfl, by simp [Value.cast]⟩

theorem related_relabelAt (τ : Equiv.Perm (Fin r)) (e : S.Y r) (X : Fin r → A) {x' : T.Y r}
    (hx : φ.toMap r e = x') : κ.Related (O.relabelAt τ e X) (O'.relabelAt τ x' X) := by
  subst hx
  exact ⟨φ.toMap_pre _ e, rfl,
    (congrArg (_ ≫ ·) (Category.comp_id _)).trans (κ.relabel_comm τ e X)⟩

theorem related_fuseAt (e : S.Y (r + 1)) (X : Fin (r + 2) → A) {x' : T.Y (r + 1)}
    (hx : φ.toMap _ e = x') : κ.Related (O.fuseAt e X) (O'.fuseAt x' X) := by
  subst hx
  exact ⟨φ.toMap_pre _ e, rfl,
    (congrArg (_ ≫ ·) (Category.comp_id _)).trans (κ.fuse_comm e X)⟩

theorem related_unitAt (e : S.Y (r + 1)) (X : Fin r → A) {x' : T.Y (r + 1)}
    (hx : φ.toMap _ e = x') : κ.Related (O.unitAt e X) (O'.unitAt x' X) := by
  subst hx
  exact ⟨φ.toMap_pre _ e, rfl,
    (congrArg (_ ≫ ·) (Category.comp_id _)).trans (κ.unit_comm e X)⟩

theorem related_mapIso (e : S.Y r) {X X' : Fin r → A} (f : X ≅ X') {x' : T.Y r}
    (hx : φ.toMap r e = x') : κ.Related (V.mapIso e f) (V'.mapIso x' f) := by
  subst hx
  exact ⟨rfl, rfl, ((congrArg (_ ≫ ·) (Category.comp_id _)).trans
    (((κ.app r).hom.app ⟨e⟩).naturality f.hom)).trans
      (congrArg (_ ≫ ·) (Category.id_comp _).symm)⟩

theorem related_transportMotion {s : ℕ} (m : DiscMotion s r) (e : S.Y r) {x y : S.Y s}
    (hx : S.pre (m.config 0) e = x) (hy : S.pre (m.config 1) e = y) {e' : T.Y r} {x' y' : T.Y s}
    (hx' : T.pre (m.config 0) e' = x') (hy' : T.pre (m.config 1) e' = y') (X : Fin s → A)
    (he : φ.toMap r e = e') :
    κ.Related (V.transportMotion m e hx hy X) (V'.transportMotion m e' hx' hy' X) := by
  subst he hx hy hx' hy'
  refine ⟨φ.toMap_pre _ e, φ.toMap_pre _ e, ?_⟩
  have h := congr_app ((κ.app s).hom.naturality (X := FundamentalGroupoid.mk _)
    (Y := FundamentalGroupoid.mk _) (Path.Homotopic.Quotient.mk (S.motionPath m e rfl rfl))) X
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact V'.transport_cast ((S.motionPath m e rfl rfl).map (φ.toMap s).continuous)
    (T.motionPath m (φ.toMap r e) rfl rfl) (φ.toMap_pre _ e) (φ.toMap_pre _ e)
    (fun t => φ.toMap_pre _ e) X

variable [BraidedCategory A] [BalancedBraided A] {P : ∀ r, Set (S.Y r)}
  {Q : ∀ r, Set (T.Y r)}

/-- Laws at families hold at their images. -/
theorem lawsOn_image (κ : Comparison O O' φ Φ) (h : O.LawsOn P) :
    O'.LawsOn fun r => φ.toMap r '' P r := by
  constructor
  case' relabel_one =>
    rintro r _ ⟨e, he, rfl⟩ X
    refine Related.eq (κ := κ) ?_ ?_ (h.relabel_one e he X)
  case' relabel_mul =>
    rintro r τ τ' _ ⟨e, he, rfl⟩ X
    refine Related.eq (κ := κ) ?_ ?_ (h.relabel_mul τ τ' e he X)
  case' fuse_relabel =>
    rintro r τ _ ⟨e, he, rfl⟩ X
    refine Related.eq (κ := κ) ?_ ?_ (h.fuse_relabel τ e he X)
  case' unit_relabel =>
    rintro r τ _ ⟨e, he, rfl⟩ X
    refine Related.eq (κ := κ) ?_ ?_ (h.unit_relabel τ e he X)
  case' fuse_fuse =>
    rintro r _ ⟨e, he, rfl⟩ a b c d T
    refine Related.eq (κ := κ) ?_ ?_ (h.fuse_fuse e he a b c d T)
  case' unit_unit =>
    rintro r _ ⟨e, he, rfl⟩ T
    refine Related.eq (κ := κ) ?_ ?_ (h.unit_unit e he T)
  case' fuse_unit =>
    rintro r _ ⟨e, he, rfl⟩ a b T
    refine Related.eq (κ := κ) ?_ ?_ (h.fuse_unit e he a b T)
  case' fuse_assoc =>
    rintro r _ ⟨e, he, rfl⟩ a b c T
    refine Related.eq (κ := κ) ?_ ?_ (h.fuse_assoc e he a b c T)
  case' fuse_unit_left =>
    rintro r _ ⟨e, he, rfl⟩ a T
    refine Related.eq (κ := κ) ?_ ?_ (h.fuse_unit_left e he a T)
  case' fuse_unit_right =>
    rintro r _ ⟨e, he, rfl⟩ a T
    refine Related.eq (κ := κ) ?_ ?_ (h.fuse_unit_right e he a T)
  case' fuse_braiding =>
    rintro r _ ⟨e, he, rfl⟩ a b T
    refine Related.eq (κ := κ) ?_ ?_ (h.fuse_braiding e he a b T)
  case' turn_twist =>
    rintro r _ ⟨e, he, rfl⟩ a T
    refine Related.eq (κ := κ) ?_ ?_ (h.turn_twist e he a T)
  all_goals repeat' first
    | refine Related.trans ?_ ?_
    | refine related_relabelAt _ _ _ _ ?_
    | refine related_fuseAt _ _ _ ?_
    | refine related_unitAt _ _ _ ?_
    | refine related_mapIso _ _ _ ?_
    | refine related_transportMotion _ _ _ _ _ _ _ _ ?_
    | refine related_cast _ _ _ _ ?_
  all_goals simp only [Map.toMap_pre]

/-- Laws at families hold at their preimages when the functor of values is faithful. -/
theorem lawsOn_preimage [Φ.Faithful] (κ : Comparison O O' φ Φ) (h : O'.LawsOn Q) :
    O.LawsOn fun r => φ.toMap r ⁻¹' Q r := by
  constructor
  case' relabel_one =>
    intro _ e he X
    refine Related.eq_of_faithful (κ := κ) ?_ ?_ (h.relabel_one _ he X)
  case' relabel_mul =>
    intro _ τ τ' e he X
    refine Related.eq_of_faithful (κ := κ) ?_ ?_ (h.relabel_mul τ τ' _ he X)
  case' fuse_relabel =>
    intro _ τ e he X
    refine Related.eq_of_faithful (κ := κ) ?_ ?_ (h.fuse_relabel τ _ he X)
  case' unit_relabel =>
    intro _ τ e he X
    refine Related.eq_of_faithful (κ := κ) ?_ ?_ (h.unit_relabel τ _ he X)
  case' fuse_fuse =>
    intro _ e he a b c d T
    refine Related.eq_of_faithful (κ := κ) ?_ ?_ (h.fuse_fuse _ he a b c d T)
  case' unit_unit =>
    intro _ e he T
    refine Related.eq_of_faithful (κ := κ) ?_ ?_ (h.unit_unit _ he T)
  case' fuse_unit =>
    intro _ e he a b T
    refine Related.eq_of_faithful (κ := κ) ?_ ?_ (h.fuse_unit _ he a b T)
  case' fuse_assoc =>
    intro _ e he a b c T
    refine Related.eq_of_faithful (κ := κ) ?_ ?_ (h.fuse_assoc _ he a b c T)
  case' fuse_unit_left =>
    intro _ e he a T
    refine Related.eq_of_faithful (κ := κ) ?_ ?_ (h.fuse_unit_left _ he a T)
  case' fuse_unit_right =>
    intro _ e he a T
    refine Related.eq_of_faithful (κ := κ) ?_ ?_ (h.fuse_unit_right _ he a T)
  case' fuse_braiding =>
    intro _ e he a b T
    refine Related.eq_of_faithful (κ := κ) ?_ ?_ (h.fuse_braiding _ he a b T)
  case' turn_twist =>
    intro _ e he a T
    refine Related.eq_of_faithful (κ := κ) ?_ ?_ (h.turn_twist _ he a T)
  all_goals repeat' first
    | refine Related.trans ?_ ?_
    | refine related_relabelAt _ _ _ _ ?_
    | refine related_fuseAt _ _ _ ?_
    | refine related_unitAt _ _ _ ?_
    | refine related_mapIso _ _ _ ?_
    | refine related_transportMotion _ _ _ _ _ _ _ _ ?_
    | refine related_cast _ _ _ _ ?_
  all_goals simp only [Map.toMap_pre]

end Comparison

end FactorizationHomology.Bridge.DiscSystem

end
