/-
The point of a site with one object.
-/
import Canon.Lemmas.ComplementaryLemmas.PointSheaves.Basic

/-!
# The site with one object

The object of a site with one object and no maps but the identity is a point, as soon as its space is not
empty: quasicompact sheaves on it are finite sets.
-/

universe w

open CategoryTheory Opposite
open AlgebraicGeometry.Perfectoid

namespace ComplementaryLemmas.PointSheaves

variable {P : PerfdData.{0, 0, w} (Discrete PUnit.{1})}

/-- A v-covering sieve contains the identity. -/
theorem id_mem_of_mem_vTopology (t : P.space.obj ⟨⟨⟩⟩) {T : Discrete PUnit.{1}} {S : Sieve T}
    (hS : S ∈ P.vTopology T) : S (𝟙 T) := by
  change P.vPrecoverage.Saturate T S at hS
  induction hS with
  | of X R hR =>
    obtain ⟨Z, g, hg⟩ : ∃ (Z : Discrete PUnit.{1}) (g : Z ⟶ X), R g := by
      obtain ⟨-, h⟩ | ⟨Z, g, rfl, -⟩ := hR
      · obtain ⟨Z, g, hg, -⟩ := h t
        exact ⟨Z, g, hg⟩
      · exact ⟨Z, g, Presieve.singleton_self g⟩
    exact ⟨Z, ⟨⟨Subsingleton.elim _ _⟩⟩, g, hg, Subsingleton.elim _ _⟩
  | top => trivial
  | pullback X S _ Y f ih => simpa using S.downward_closed ih f
  | transitive X S R _ _ ih ih' => simpa using ih' ih

/-- A jointly covering family takes every value. -/
theorem exists_eq_of_jointlyCovers (t : P.space.obj ⟨⟨⟩⟩) {F : (Discrete PUnit.{1})ᵒᵖ ⥤ Type}
    {ι : Type*} {s : ι → F.obj (op ⟨⟨⟩⟩)} (hs : P.JointlyCovers F (fun _ => ⟨⟨⟩⟩) s)
    (x : F.obj (op ⟨⟨⟩⟩)) : ∃ i, s i = x := by
  obtain ⟨⟨⟨⟩⟩, g, g', ⟨i, h, e⟩, -⟩ := id_mem_of_mem_vTopology t (hs _ x)
  rw [Subsingleton.elim h (𝟙 _), Subsingleton.elim g' (𝟙 _), op_id, F.map_id_apply,
    F.map_id_apply] at e
  exact ⟨i, e⟩

/-- A family that takes every value is jointly covering. -/
theorem jointlyCovers_of_surjective {F : (Discrete PUnit.{1})ᵒᵖ ⥤ Type} {ι : Type*}
    {s : ι → F.obj (op ⟨⟨⟩⟩)} (hs : Function.Surjective s) :
    P.JointlyCovers F (fun _ => ⟨⟨⟩⟩) s := fun T x => by
  obtain ⟨⟨⟩⟩ := T
  obtain ⟨i, rfl⟩ := hs x
  exact P.vTopology.covering_of_eq_top (Sieve.id_mem_iff_eq_top.1
    ⟨_, 𝟙 _, 𝟙 _, ⟨i, 𝟙 _, rfl⟩, Category.id_comp _⟩)

/-- The object of a site with one object is a point. -/
theorem isPoint_onePoint (t : P.space.obj ⟨⟨⟩⟩) : IsPoint P ⟨⟨⟩⟩ where
  isQuasiCompact ι X s hs := by
    obtain ⟨i, -⟩ := exists_eq_of_jointlyCovers t (s := s) hs (𝟙 _)
    exact ⟨{i}, jointlyCovers_of_surjective fun _ =>
      ⟨⟨i, Finset.mem_singleton_self i⟩,
        Subsingleton.elim (α := (⟨⟨⟩⟩ : Discrete PUnit.{1}) ⟶ ⟨⟨⟩⟩) _ _⟩⟩
  finite F hF := by
    obtain ⟨u, hu⟩ := hF (F.obj (op ⟨⟨⟩⟩)) (fun _ => ⟨⟨⟩⟩) id
      (jointlyCovers_of_surjective Function.surjective_id)
    exact @Finite.of_surjective _ _ (@Finite.of_fintype _ (FinsetCoe.fintype u)) (fun i : u => i.1)
      (exists_eq_of_jointlyCovers t hu)

end ComplementaryLemmas.PointSheaves
