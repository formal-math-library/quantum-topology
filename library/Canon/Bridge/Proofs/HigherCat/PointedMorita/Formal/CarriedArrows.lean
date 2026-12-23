import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.FoldArrows

/-!
# Morphisms with one arrow

Morphisms of the homotopy category of points with one arrow are equal up to their ends; composites
and inverses of such morphisms again have one arrow.

## Main results

* `HigherCat.HoPoint.heq_of_arrow_eq`, `HigherCat.HoPoint.arrow_comp_congr`,
  `HigherCat.HoPoint.arrow_inv_congr`, `HigherCat.HoPoint.IsCarried`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace HoPoint

variable {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z} {p q r p' q' r' : HoPoint hZ}

/-- Morphisms with one arrow are equal up to their ends. -/
theorem heq_of_arrow_eq {f : p ⟶ q} {g : p' ⟶ q'} (h : arrow f = arrow g) : HEq f g := by
  obtain rfl := eq_of_arrow_eq_left h
  obtain rfl := eq_of_arrow_eq_right h
  exact heq_of_eq (arrow_injective h)

/-- Composites of morphisms with one arrow have one arrow. -/
theorem arrow_comp_congr {f : p ⟶ q} {g : q ⟶ r} {f' : p' ⟶ q'} {g' : q' ⟶ r'}
    (hf : arrow f = arrow f') (hg : arrow g = arrow g') : arrow (f ≫ g) = arrow (f' ≫ g') := by
  obtain rfl := eq_of_arrow_eq_left hf
  obtain rfl := eq_of_arrow_eq_right hf
  obtain rfl := eq_of_arrow_eq_right hg
  rw [arrow_injective hf, arrow_injective hg]

/-- Inverses of isomorphisms with one arrow have one arrow. -/
theorem arrow_inv_congr {f : p ⟶ q} {f' : p' ⟶ q'} [IsIso f] [IsIso f']
    (h : arrow f = arrow f') : arrow (inv f) = arrow (inv f') := by
  obtain rfl := eq_of_arrow_eq_left h
  obtain rfl := eq_of_arrow_eq_right h
  obtain rfl := arrow_injective h
  rfl

/-- A morphism with the arrow of an invertible one is invertible. -/
theorem isIso_of_arrow_eq {f : p ⟶ q} {g : p' ⟶ q'} (h : arrow f = arrow g) [IsIso g] :
    IsIso f :=
  (isIso_iff _).2 (h ▸ (isIso_iff _).1 inferInstance)

/-- An identification of the target does not change the arrow. -/
theorem arrow_comp_eqToHom (f : p ⟶ q) (hq : q = q') : arrow (f ≫ eqToHom hq) = arrow f := by
  subst hq
  simp

/-- A transformation which is one between identifications has its arrows. -/
theorem arrow_app_of_eq {C : Type*} [Category C] {F F' G G' : C ⥤ HoPoint hZ} {h : F = F'}
    {h' : G' = G} (σ : F ⟶ G) (τ : F' ⟶ G') (e : σ = eqToHom h ≫ τ ≫ eqToHom h') (x : C) :
    arrow (σ.app x) = arrow (τ.app x) := by
  subst h h' e
  simp

section Carried

variable {C D : Type*} [Category C] [Category D] {Z' : SimplicialObject SSet.{u}}
  {hZ' : IsSegalSpace Z'} {G G' H H' : C ⥤ HoPoint hZ} {K K' L L' : D ⥤ HoPoint hZ'}

/-- A functor and a map of objects carry one transformation to another, arrow by arrow. -/
def IsCarried (F : HoPoint hZ ⥤ HoPoint hZ') (R : C → D) (τ : G ⟶ H) (τ' : K ⟶ L) : Prop :=
  ∀ x, arrow (F.map (τ.app x)) = arrow (τ'.app (R x))

variable {F : HoPoint hZ ⥤ HoPoint hZ'} {R : C → D}

/-- A carried transformation after identifications is carried. -/
theorem IsCarried.eqToHom_comp {e : G = G'} {τ : G' ⟶ H} {e' : K = K'} {τ' : K' ⟶ L}
    (hτ : IsCarried F R τ τ') : IsCarried F R (eqToHom e ≫ τ) (eqToHom e' ≫ τ') := by
  subst e e'
  simpa using hτ

/-- A composite of carried transformations is carried. -/
theorem IsCarried.comp {σ : G ⟶ H} {τ : H ⟶ H'} {σ' : K ⟶ L} {τ' : L ⟶ L'}
    (hσ : IsCarried F R σ σ') (hτ : IsCarried F R τ τ') :
    IsCarried F R (σ ≫ τ) (σ' ≫ τ') := fun x => by
  simpa using arrow_comp_congr (hσ x) (hτ x)

/-- A carried transformation between identifications is carried. -/
theorem IsCarried.eqToHom_conj {e : G = G'} {τ : G' ⟶ H} {d : H = H'} {e' : K = K'}
    {τ' : K' ⟶ L} {d' : L = L'} (hτ : IsCarried F R τ τ') :
    IsCarried F R (eqToHom e ≫ τ ≫ eqToHom d) (eqToHom e' ≫ τ' ≫ eqToHom d') := by
  subst e e' d d'
  simpa using hτ

/-- Inverses of carried isomorphisms are carried, up to their ends. -/
theorem IsCarried.heq_inv {τ : G ⟶ H} {τ' : K ⟶ L} (hτ : IsCarried F R τ τ') (i : IsIso τ)
    (i' : IsIso τ') (x : C) : HEq (F.map (inv (τ.app x))) (inv (τ'.app (R x))) := by
  refine heq_of_arrow_eq ?_
  rw [Functor.map_inv]
  exact arrow_inv_congr (hτ x)

end Carried

end HoPoint

end HigherCat
