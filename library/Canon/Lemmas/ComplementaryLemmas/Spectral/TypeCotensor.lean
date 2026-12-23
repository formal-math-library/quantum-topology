import Canon.Lemmas.ComplementaryLemmas.Spectral.TensorFunctor
import Canon.Lemmas.ComplementaryLemmas.Spectral.TypeCoalgebra

/-!
# Tensor powers of a commutative monoid

In the opposite of the category of types, with its coproduct, the `n`-th tensor power of a
commutative monoid `M` is `Mⁿ`. Every tensor product of tuples sends the inert maps to the
projections of `Mⁿ` and the fold map to the product of `M`.

## Main results

* `ComplementaryLemmas.TypeFamily.map_monoidMap_rho`
* `ComplementaryLemmas.TypeFamily.monoidMap_fold`
-/

noncomputable section

open CategoryTheory Limits Simplicial SSet Opposite

namespace ComplementaryLemmas

namespace TypeFamily

/-- A type as a family of one type. -/
abbrev single (X : Type) : AsSmall.{1} TypeFamily :=
  one fun _ => X

/-- A family of types. -/
abbrev tuple {n : ℕ} (A : Fin n → Type) : AsSmall.{1} TypeFamily :=
  AsSmall.up.obj ⟨n, A⟩

/-- A function, as a map of families of one type. -/
def ofFun {X Y : Type} (k : Y → X) : single X ⟶ single Y :=
  AsSmall.up.map ⟨𝟙 _, fun i z => k (z i rfl)⟩

/-- A function on the product of a family, as a map to the family. -/
def toTuple {n : ℕ} {A : Fin n → Type} {X : Type} (e : (∀ j, A j) → X) : single X ⟶ tuple A :=
  AsSmall.up.map ⟨FinBasedSet.fold n, fun i z => e fun j => z j (fold_eq j i)⟩

theorem toTuple_over {n : ℕ} {A : Fin n → Type} {X : Type} (e : (∀ j, A j) → X) :
    (nerveOver overFin).app _ (nerve.edgeMk (toTuple e)).edge = foldOpEdge.{1} n :=
  nerveMap_app_mk₁ overFin _

theorem existsUnique_toTuple {n : ℕ} {A : Fin n → Type} {X : Type} (e : (∀ j, A j) ≃ X)
    {C : TypeFamily} (ω : (show FinBasedSet.Skel from (1 : ℕ)) ⟶ (show FinBasedSet.Skel from C.n))
    (g : C ⟶ ⟨n, A⟩) (hg : FinBasedSet.fold n ≫ ω = g.base) :
    ∃! k : C ⟶ ⟨1, fun _ => X⟩, k.base = ω ∧ k ≫ AsSmall.down.map (toTuple e) = g := by
  obtain ⟨γ, g⟩ := g
  obtain rfl : FinBasedSet.fold n ≫ ω = γ := hg
  refine ⟨⟨ω, fun l z => g l fun j hj => e.symm (z (0 : Fin 1) hj) j⟩, ⟨rfl, ?_⟩, ?_⟩
  · exact Hom.ext' rfl fun l z => congrArg (g l) (funext fun j => funext fun hj =>
      congrFun (e.symm_apply_apply _) j)
  · rintro ⟨ω', k⟩ ⟨rfl, hk⟩
    refine Hom.ext' rfl fun l z => ?_
    refine Eq.trans ?_ (Hom.congr_fn hk l fun j hj => e.symm (z (0 : Fin 1) hj) j)
    refine congrArg (k l) (funext fun i => funext fun hi => ?_)
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    exact (e.apply_symm_apply _).symm

/-- A bijection from the product of a family gives a Cartesian map. -/
theorem isCartesianEdge_toTuple {n : ℕ} {A : Fin n → Type} {X : Type} (e : (∀ j, A j) ≃ X) :
    IsCartesianEdge (nerveOver overFin) (nerve.edgeMk (toTuple e)).edge := by
  refine (SatakeTheory.isCartesianEdge_nerveMap_mk₁_iff overFin _).2 ?_
  intro C g w h
  obtain ⟨k, ⟨hk1, hk2⟩, hk3⟩ := existsUnique_toTuple e (AsSmall.down.map w.unop)
    (AsSmall.down.map g) (congrArg (fun s : overFin.obj C ⟶ overFin.obj (tuple A) =>
      AsSmall.down.map s.unop) h)
  exact ⟨AsSmall.up.map k, ⟨congrArg (fun s => (AsSmall.up.map s).op) hk1,
    congrArg AsSmall.up.map hk2⟩, fun l hl => congrArg AsSmall.up.map (hk3 (AsSmall.down.map l)
      ⟨congrArg (fun s : overFin.obj C ⟶ overFin.obj (single X) => AsSmall.down.map s.unop) hl.1,
        congrArg AsSmall.down.map hl.2⟩)⟩

section Member

variable {n : ℕ} {M : Type}

/-- The restriction to one member, extended by one-point types. -/
def memberEquiv (M : Type) (i : Fin n) : (∀ j : Fin n, PLift (j = i) → M) ≃ M where
  toFun z := z i ⟨rfl⟩
  invFun m _ _ := m
  left_inv z := funext fun j => funext fun h => by
    obtain ⟨rfl⟩ := h
    rfl
  right_inv _ := rfl

theorem rho_self (i : Fin n) : (FinBasedSet.rho n i).hom.hom.toFun (some i) = some (0 : Fin 1) :=
  if_pos rfl

/-- The member `i`, in its place in the family of one-point types. -/
def place (M : Type) (i : Fin n) :
    single M ⟶ tuple fun j : Fin n => PLift (j = i) → M :=
  AsSmall.up.map ⟨FinBasedSet.rho n i, fun k z => z i (by
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) k 0
    exact rho_self i) ⟨rfl⟩⟩

/-- The inclusion of the point `i`. -/
def point (i : Fin n) : (show FinBasedSet.Skel from (1 : ℕ)) ⟶ (show FinBasedSet.Skel from n) :=
  InducedCategory.homMk (ObjectProperty.homMk ⟨fun x => x.map fun _ => i, rfl⟩)

def retract (M : Type) (i : Fin n) :
    (tuple fun j : Fin n => PLift (j = i) → M) ⟶ single M :=
  AsSmall.up.map ⟨point i, fun _ z h => z (0 : Fin 1) (congrArg some h.down.symm)⟩

theorem point_comp (i : Fin n) (φ : (show FinBasedSet.Skel from n) ⟶
    (show FinBasedSet.Skel from (1 : ℕ))) (h : φ.hom.hom.toFun (some i) = some (0 : Fin 1)) :
    point i ≫ φ = 𝟙 _ := by
  refine InducedCategory.hom_ext (ObjectProperty.hom_ext _ (Pointed.Hom.ext (funext fun x => ?_)))
  rcases x with _ | k
  · exact φ.hom.hom.map_point
  · exact h.trans (congrArg some (Subsingleton.elim (α := Fin 1) 0 k))

theorem toTuple_retract (i : Fin n) : toTuple (memberEquiv M i) ≫ retract M i = 𝟙 _ := by
  refine ULift.ext _ _ (Hom.ext' (point_comp i _ rfl) fun k z => ?_)
  obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) k 0
  rfl

theorem place_retract (i : Fin n) : place M i ≫ retract M i = 𝟙 _ := by
  refine ULift.ext _ _ (Hom.ext' (point_comp i _ (rho_self i)) fun k z => ?_)
  obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) k 0
  rfl

end Member

/-- The inclusion of a member in the whole family. -/
def extend (M : Type) {n : ℕ} (i : Fin n) :
    (tuple fun j : Fin n => PLift (j = i) → M) ⟶ tuple fun _ : Fin n => M :=
  AsSmall.up.map ⟨𝟙 _, fun j z _ => z j rfl⟩

theorem toTuple_extend {M : Type} {n : ℕ} (i : Fin n) :
    toTuple (memberEquiv M i) ≫ extend M i = ofFun (fun z : Fin n → M => z i) ≫ toTuple id :=
  ULift.ext _ _ (Hom.ext' rfl fun _ _ => rfl)

section Monoid

variable {M : Type} [CommMonoid M]

/-- The map of the commutative monoid `M` over a map of finite pointed sets. -/
def monoidMap (M : Type) [CommMonoid M] {m n : ℕ}
    (φ : (show FinBasedSet.Skel from m) ⟶ (show FinBasedSet.Skel from n)) :
    (tuple fun _ : Fin n => M) ⟶ tuple fun _ : Fin m => M :=
  (sectionOver M).map (AsSmall.up.map φ).op

/-- The map of `M` over the fold map is its product. -/
theorem monoidMap_fold (n : ℕ) : monoidMap M (FinBasedSet.fold n) =
    ofFun (fun z : Fin n → M => ∏ j, z j) ≫ toTuple id := by
  refine ULift.ext _ _ (Hom.ext' rfl fun i z => ?_)
  exact Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun j => fold_eq j i)
    (fun j : {j : Fin n // _} => z j.1 j.2) (fun j => z j (fold_eq j i)) fun _ => rfl

theorem place_extend {n : ℕ} (i : Fin n) :
    place M i ≫ extend M i = monoidMap M (FinBasedSet.rho n i) := by
  refine ULift.ext _ _ (Hom.ext' rfl fun k z => ?_)
  exact (fibreProd_of_isInert M (FinBasedSet.rho n i) (isInert_rho i) k z i _).symm

/-- A functor that makes products of families invertible sends the map of `M` over `ρⁱ` to the
projection of `Mⁿ`. -/
theorem map_monoidMap_rho {D : Type*} [Category* D] (F : AsSmall.{1} TypeFamily ⥤ D) {n : ℕ}
    (hF : ∀ {A : Fin n → Type} {X : Type} (e : (∀ j, A j) ≃ X), IsIso (F.map (toTuple e)))
    (i : Fin n) : F.map (monoidMap M (FinBasedSet.rho n i)) =
      F.map (ofFun fun z : Fin n → M => z i) ≫ F.map (toTuple id) := by
  have := hF (memberEquiv M i)
  have h1 : F.map (toTuple (memberEquiv M i)) ≫ F.map (retract M i) = 𝟙 _ := by
    rw [← F.map_comp, toTuple_retract, F.map_id]
  have h2 : F.map (place M i) ≫ F.map (retract M i) = 𝟙 _ := by
    rw [← F.map_comp, place_retract, F.map_id]
  have h3 : F.map (place M i) = F.map (toTuple (memberEquiv M i)) := by
    have h4 : F.map (retract M i) = inv (F.map (toTuple (memberEquiv M i))) :=
      (IsIso.inv_eq_of_hom_inv_id h1).symm
    rw [h4] at h2
    exact ((IsIso.comp_inv_eq _).1 h2).trans (Category.id_comp _)
  rw [← place_extend, F.map_comp, h3, ← F.map_comp, toTuple_extend, F.map_comp]

end Monoid

end TypeFamily

end ComplementaryLemmas

end
