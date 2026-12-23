/-
Braided module categories at a marked point: existence and uniqueness.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Existence.Marked
import Canon.Lemmas.FactorizationHomology.MarkedCharts

/-!
# The modules at a marked point

* `FactorizationHomology.IsMarkedPointModuleOf.unique`: a map from marked discs gives the marked
  plane one braided module category at most.
* `FactorizationHomology.exists_forall_isMarkedPointModuleOf_iff`: every balanced braided module
  category is the one of some map from marked discs.
* `FactorizationHomology.Mkd2Op.existsUnique_isMulBesideLifts`: the square that forgets a marked
  plane and multiplies two planes beside it lifts to marked surfaces in one way.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial PrTensor

noncomputable section

/-- A 2-simplex is the monodromy of one braided module category at most. -/
theorem PrTensor.PrOp.IsMonodromyCell.unique {k : Type w} [CommRing k] {A M : Pr.{w, w, w + 1} k}
    [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
    [MonoidalRightAction A.carrier M.carrier]
    {E E' : TensorCat.BraidedModuleCategory A.carrier M.carrier} {S : (PrOp.{w} k) _⦋2⦌}
    (h : IsMonodromyCell A M E S) (h' : IsMonodromyCell A M E' S) : E = E' := by
  obtain ⟨hM, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  have e := congrArg Fam.Hom.multiIso (homotopy_injective (h.symm.trans h'))
  have key : E.aut = E'.aut := by
    ext m a
    simp only [Fam.monodromyCell, Fam.Hom.multiIso_homOfMultiIso] at e
    exact congrArg (fun i => i.hom.app ((Fam.pairFunctor M A).obj (m, a))) e
  cases E
  cases E'
  congr

namespace FactorizationHomology

variable {k : Type w} [CommRing k] {A M : Pr.{w, w, w + 1} k}
  [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]

/-- A map from marked discs gives the marked plane one braided module category over `A` at most. -/
theorem IsMarkedPointModuleOf.unique {H : (Disk2MkdOp.{w + 1}).toSSet ⟶ PrOp.{w} k}
    {E E' : TensorCat.BraidedModuleCategory A.carrier M.carrier}
    (h : IsMarkedPointModuleOf H A M E) (h' : IsMarkedPointModuleOf H A M E') : E = E' := by
  obtain ⟨⟨_, _, _, _, _, l, ⟨-, -, -, -, -, γ, hγ, hl⟩, -, hE⟩, -⟩ := h
  obtain ⟨⟨_, _, _, _, _, l', ⟨-, -, -, -, -, γ', hγ', hl'⟩, -, hE'⟩, -⟩ := h'
  obtain rfl : γ = γ' := Path.ext (funext fun t => (hγ t).trans (hγ' t).symm)
  obtain rfl : l = l' := Subtype.ext (hl.unique hl')
  exact hE.unique hE'

/-- **Every balanced braided module category is the module at a marked point**: over a field some
map from marked discs gives the marked plane this braided module category and no other. -/
theorem exists_forall_isMarkedPointModuleOf_iff {k : Type w} [Field k] {A M : Pr.{w, w, w + 1} k}
    [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [Pr.IsTensorCategory k A]
    [MonoidalRightAction A.carrier M.carrier] [Pr.IsRightModuleCategory k A M]
    {E : TensorCat.BraidedModuleCategory A.carrier M.carrier} {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    {φ : 𝟭 M.carrier ≅ 𝟭 M.carrier} (h : E.IsBalancedBy θ φ) :
    ∃ H : (Disk2MkdOp.{w + 1}).toSSet ⟶ PrOp.{w} k,
      ∀ E', IsMarkedPointModuleOf H A M E' ↔ E' = E := by
  obtain ⟨𝔾, _, _, ⟨-, -, h𝔾, -⟩, -⟩ :=
    Bridge.exists_isMarkedFactorizationHomologyOf A h.1 (𝟙 _) M E φ h
  exact ⟨_, fun E' => ⟨fun h' => h'.unique h𝔾, fun e => e ▸ h𝔾⟩⟩

/-- The square that forgets a marked plane and multiplies two planes beside it consists of two
triangles of marked surfaces, and these are unique. -/
theorem Mkd2Op.existsUnique_isMulBesideLifts :
    ∃! p : (Mkd2Op.{w + 1}).1 _⦋2⦌ × (Mkd2Op.{w + 1}).1 _⦋2⦌, IsMulBesideLifts p.1 p.2 :=
  ⟨(_, _), Bridge.isMulBesideLifts_pieces, fun _ h =>
    Prod.ext (h.1.unique Bridge.isMulBesideLifts_pieces.1)
      (h.2.unique Bridge.isMulBesideLifts_pieces.2)⟩

end FactorizationHomology

end
