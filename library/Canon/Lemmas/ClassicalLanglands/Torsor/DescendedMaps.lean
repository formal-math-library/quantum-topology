import Canon.Lemmas.ClassicalLanglands.BunG.Descent.Torsor
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Equivariant

/-!
# Maps out of descended torsors

A torsor on `Y` that restricts to given torsors on the members of a covering sieve receives and
gives exactly the maps that are compatible families on the members.

## Main results

* `AlgebraicGeometry.SchemeTorsor.existsUnique_mapOver_of_members`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

namespace AlgebraicGeometry.SchemeTorsor

open SieveDescent

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' : Over B} {R : Sieve Y.left}

/-- **Maps out of a descended torsor** over `g : Y ⟶ Y'` are compatible maps out of its members. -/
theorem existsUnique_mapOver_of_members (hR : R ∈ Scheme.fppfTopology Y.left)
    {Q : SchemeTorsor G Y} {Q' : SchemeTorsor G Y'}
    {P : ∀ i : R.arrows.category, SchemeTorsor G (member i)}
    (e : ∀ i, MapOver (memberι i) (P i) Q) (g : Y ⟶ Y')
    (m : ∀ i, MapOver (memberι i ≫ g) (P i) Q')
    (hm : ∀ {i j} (a : i ⟶ j) (ν : MapOver (memberMap a) (P i) (P j)),
      ν.hom ≫ (e j).hom = (e i).hom → ν.hom ≫ (m j).hom = (m i).hom) :
    ∃! n : MapOver g Q Q', ∀ i, (e i).hom ≫ n.hom = (m i).hom := by
  have hz : ∀ i, IsPullback (e i).hom (P i).proj Q.proj (memberι i) := fun i => (e i).isPullback
  obtain ⟨n, hn, huniq⟩ := existsUnique_glue hR Q.proj hz (fun i => (m i).hom)
    fun {i j} a v h₁ h₂ => by
      let ν := (e j).lift (e i) (memberMap a) (memberMap_memberι a)
      have hv : v = ν.hom := (e j).isPullback.hom_ext
        (h₁.trans (MapOver.lift_hom_fst _ _ _ _).symm) (h₂.trans ν.isPullback.w.symm)
      rw [hv]
      exact hm a ν (MapOver.lift_hom_fst _ _ _ _)
  have hproj : n ≫ Q'.proj = Q.proj ≫ g :=
    hom_ext_of_isPullback hR Q.proj hz fun i => by
      rw [reassoc_of% (hn i), reassoc_of% (e i).isPullback.w, (m i).isPullback.w]
  have hact : Q.act ≫ n = lift (fst _ _ ≫ n) (snd _ _) ≫ Q'.act := by
    refine hom_ext_of_isPullback hR (fst Q.tot G ≫ Q.proj)
      (fun i => (isPullback_map_fst (e i).hom G).paste_vert (hz i)) fun i => ?_
    rw [← reassoc_of% (e i).act_hom, hn i, (m i).act_hom, comp_lift_assoc,
      lift_fst_assoc, lift_snd, Category.assoc, hn i]
  exact ⟨⟨n, isPullback_of_equivariant n hproj hact, hact⟩, hn,
    fun n' hn' => MapOver.ext (huniq n'.hom hn')⟩

/-- Maps out of a torsor agree if they agree on the members of a covering sieve. -/
theorem mapOver_ext_of_members (hR : R ∈ Scheme.fppfTopology Y.left) {Q : SchemeTorsor G Y}
    {Q' : SchemeTorsor G Y'} {P : ∀ i : R.arrows.category, SchemeTorsor G (member i)}
    (e : ∀ i, MapOver (memberι i) (P i) Q) {g g' : Y ⟶ Y'} {n : MapOver g Q Q'}
    {n' : MapOver g' Q Q'} (h : ∀ i, (e i).hom ≫ n.hom = (e i).hom ≫ n'.hom) : n.hom = n'.hom :=
  hom_ext_of_isPullback hR Q.proj (fun i => (e i).isPullback) h

end AlgebraicGeometry.SchemeTorsor
