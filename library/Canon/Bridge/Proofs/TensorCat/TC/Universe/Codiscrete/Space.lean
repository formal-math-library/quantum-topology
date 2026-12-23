import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# The nerve of a codiscrete category as a target of maps

A map into the nerve of the codiscrete category on `T` is a function on vertices. Such maps
therefore extend along monomorphisms as soon as `T` is nonempty; in particular the nerve is then a
Kan complex.
-/

universe w

open CategoryTheory Simplicial Opposite

namespace Canon.codiscreteSpace

variable {T : Type w} {X Y : SSet.{w}}

/-- The map into the nerve of a codiscrete category given by a function on vertices. -/
def lift (c : X _⦋0⦌ → T) : X ⟶ nerve (Codiscrete T) where
  app l := ↾fun x ↦ Codiscrete.equivFun.symm
    fun k ↦ c (X.map (SimplexCategory.const ⦋0⦌ l.unop k).op x)
  naturality l l' a := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Codiscrete.equivFun.injective (funext fun k ↦ ?_)
    change c (X.map (SimplexCategory.const ⦋0⦌ l'.unop k).op (X.map a x)) =
      c (X.map (SimplexCategory.const ⦋0⦌ l.unop (a.unop.toOrderHom k)).op x)
    rw [← Functor.map_comp_apply]
    rfl

/-- The function on vertices of a map into the nerve of a codiscrete category. -/
abbrev vertices (u : X ⟶ nerve (Codiscrete T)) (x : X _⦋0⦌) : T :=
  Codiscrete.equivFun (u.app (op ⦋0⦌) x) 0

lemma vertices_comp (f : X ⟶ Y) (u : Y ⟶ nerve (Codiscrete T)) (x : X _⦋0⦌) :
    vertices (f ≫ u) x = vertices u (f.app _ x) :=
  rfl

lemma vertices_lift (c : X _⦋0⦌ → T) : vertices (lift c) = c := by
  funext x
  change c (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1)).op x) = c x
  rw [SimplexCategory.const_eq_id]
  simp

lemma hom_ext {u v : X ⟶ nerve (Codiscrete T)} (h : vertices u = vertices v) : u = v := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    Codiscrete.equivFun.injective (funext fun k ↦ ?_)
  have := congrFun h (X.map (SimplexCategory.const ⦋0⦌ l.unop k).op x)
  simpa only [vertices, NatTrans.naturality_apply] using! this

lemma exists_extension [Nonempty T] (f : X ⟶ Y) [Mono f] (u : X ⟶ nerve (Codiscrete T)) :
    ∃ v : Y ⟶ nerve (Codiscrete T), f ≫ v = u := by
  have hf : Function.Injective (f.app (op ⦋0⦌)) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app f).1 inferInstance _)
  refine ⟨lift (Function.extend (f.app (op ⦋0⦌)) (vertices u) fun _ ↦ Classical.arbitrary T),
    hom_ext (funext fun x ↦ ?_)⟩
  rw [vertices_comp, vertices_lift, hf.extend_apply]

lemma kanComplex [Nonempty T] : SSet.KanComplex (nerve (Codiscrete T)) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  obtain ⟨v, hv⟩ := exists_extension Λ[n + 1, i].ι hf.desc
  refine ⟨v, fun j hj ↦ ?_⟩
  rw [← SSet.horn.ι_ι i j hj, Category.assoc, hv]
  simp

end Canon.codiscreteSpace
