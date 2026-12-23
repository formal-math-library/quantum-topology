import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Cylinder
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Descent
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.TheoremFour
import Canon.Other.Proofs.Lemmas.LinkHomology.Movie
import Canon.Other.Proofs.Lemmas.LinkHomology.MovieEuler
import Canon.Other.Proofs.Lemmas.LinkHomology.MovieHalves

/-!
# The formal value of a cobordism between drawn ends

A cobordism between two links with diagrams drawn on them has one morphism of `Kob/±h(∅)`: the
class of a formal map of a movie of any cobordism isotopic to it relative to the boundary.

## Main results

* `Canon.LinkCobordism.IsFormalValue`: the value, with `IsFormalValue.eq`;
* `IsFormalValue.of_isotopic`, `.of_isCylinder`, `.composite`: its laws.
-/

noncomputable section

open CategoryTheory

namespace Canon.LinkCobordism

open BarNatan LinkHomology

variable {L₀ L₁ L₂ : Link} {D₀ D₁ D₂ : LinkDiagram}

/-- `g` is the class of a formal map of a movie, between the drawings `V₀` and `V₁`, of a
cobordism isotopic to `S` relative to the boundary. -/
def IsFormalValue (S : LinkCobordism L₀ L₁) (V₀ : D₀.Drawing L₀) (V₁ : D₁.Drawing L₁)
    (g : (toKobUpToSign ℤ).obj
        ((VirtualTangleDiagram.ofLinkDiagram D₀).bracket ℤ V₀.isPlanar_ofLinkDiagram) ⟶
      (toKobUpToSign ℤ).obj
        ((VirtualTangleDiagram.ofLinkDiagram D₁).bracket ℤ V₁.isPlanar_ofLinkDiagram)) : Prop :=
  ∃ (T : LinkCobordism L₀ L₁) (J : Movie T 0 V₀ 1 V₁) (φ : _), S.IsIsotopicRelBoundary T ∧
    J.IsFormalMovieMap ℤ V₀.isPlanar_ofLinkDiagram V₁.isPlanar_ofLinkDiagram φ ∧
    g = (toKobUpToSign ℤ).map φ

variable {S S' : LinkCobordism L₀ L₁} {V₀ : D₀.Drawing L₀} {V₁ : D₁.Drawing L₁}

namespace IsFormalValue

variable {g g' : _}

/-- The value is unique. -/
theorem eq (h : S.IsFormalValue V₀ V₁ g) (h' : S.IsFormalValue V₀ V₁ g') : g = g' := by
  obtain ⟨T, J, φ, hT, hφ, rfl⟩ := h
  obtain ⟨T', J', φ', hT', hφ', rfl⟩ := h'
  exact LinkCobordism.toKobUpToSign_map_eq_of_isIsotopicRelBoundary ⟨L₀, D₀, V₀⟩ ⟨L₁, D₁, V₁⟩
    _ _ T T' (hT.symm.trans hT') J J' φ φ' hφ hφ'

/-- A cobordism isotopic relative to the boundary has the same value. -/
theorem of_isotopic (h : S.IsFormalValue V₀ V₁ g) (hS : S'.IsIsotopicRelBoundary S) :
    S'.IsFormalValue V₀ V₁ g := by
  obtain ⟨T, J, φ, hT, hφ, rfl⟩ := h
  exact ⟨T, J, φ, hS.trans hT, hφ, rfl⟩

/-- The value of a cylinder between two copies of one drawing is the identity. -/
theorem of_isCylinder {L : Link} {S : LinkCobordism L L} (hS : S.IsCylinder) {D : LinkDiagram}
    (V : D.Drawing L) : S.IsFormalValue V V (𝟙 _) := by
  obtain rfl := hS.eq_product
  obtain ⟨J, hJ⟩ := exists_movie_product (k := ℤ) V
  obtain ⟨φ, hφ⟩ :=
    J.exists_isFormalMovieMap (k := ℤ) V.isPlanar_ofLinkDiagram V.isPlanar_ofLinkDiagram
  refine ⟨_, J, φ, .refl _, hφ, ?_⟩
  rw [hJ _ φ hφ]
  exact ((toKobUpToSign ℤ).map_id _).symm

/-- The value of a composite is the composite of the values. -/
theorem composite {S' : LinkCobordism L₁ L₂} {U : LinkCobordism L₀ L₂} {V₂ : D₂.Drawing L₂}
    {g' : _} (hU : S.IsComposite S' U) (h : S.IsFormalValue V₀ V₁ g)
    (h' : S'.IsFormalValue V₁ V₂ g') : U.IsFormalValue V₀ V₂ (g ≫ g') := by
  obtain ⟨S₁, S₁', hS₁, hS₁', hhalves⟩ := hU
  obtain ⟨S₂, hS₂, hin⟩ := S₁.exists_movie_isotopicRelCollars
    (IsSliceAt.isGenericOver_of_drawing S₁.slice_zero V₀)
    (IsSliceAt.isGenericOver_of_drawing S₁.slice_one V₁)
  obtain ⟨S₂', hS₂', hin'⟩ := S₁'.exists_movie_isotopicRelCollars
    (IsSliceAt.isGenericOver_of_drawing S₁'.slice_zero V₁)
    (IsSliceAt.isGenericOver_of_drawing S₁'.slice_one V₂)
  obtain ⟨T, hT, hhalves'⟩ := HasHalves.exists_isotopic hhalves hS₂ hS₂'
  obtain ⟨K⟩ := hin.nonempty_movie V₀ V₁
  obtain ⟨K'⟩ := hin'.nonempty_movie V₁ V₂
  obtain ⟨ψ, hψ⟩ :=
    K.exists_isFormalMovieMap (k := ℤ) V₀.isPlanar_ofLinkDiagram V₁.isPlanar_ofLinkDiagram
  obtain ⟨ψ', hψ'⟩ :=
    K'.exists_isFormalMovieMap (k := ℤ) V₁.isPlanar_ofLinkDiagram V₂.isPlanar_ofLinkDiagram
  have key : ∀ a m m' b : ℝ, a = 0 → b = 1 → m' = m →
      ∀ (A : Movie T a V₀ m V₁) (B : Movie T m' V₁ b V₂),
        A.IsFormalMovieMap ℤ V₀.isPlanar_ofLinkDiagram V₁.isPlanar_ofLinkDiagram ψ →
        B.IsFormalMovieMap ℤ V₁.isPlanar_ofLinkDiagram V₂.isPlanar_ofLinkDiagram ψ' →
          ∃ M : Movie T 0 V₀ 1 V₂, M.IsFormalMovieMap ℤ V₀.isPlanar_ofLinkDiagram
            V₂.isPlanar_ofLinkDiagram (ψ ≫ ψ') := by
    rintro a m m' b rfl rfl rfl A B hA hB
    exact ⟨A.append B,
      (Movie.isFormalMovieMap_append_iff A B _ _ _).2 ⟨_, ψ, ψ', hA, hB, rfl⟩⟩
  obtain ⟨M, hM⟩ := key _ _ _ _ (by norm_num) (by norm_num) (by norm_num) _ _
    ((Movie.isFormalMovieMap_retime_iff K hhalves'.agreesRetimed_lower _ _ ψ).2 hψ)
    ((Movie.isFormalMovieMap_retime_iff K' hhalves'.agreesRetimed_upper _ _ ψ').2 hψ')
  refine ⟨T, M, _, hT, hM, ?_⟩
  rw [h.eq ⟨S₂, K, ψ, hS₁.trans hS₂.isIsotopicRelBoundary, hψ, rfl⟩,
    h'.eq ⟨S₂', K', ψ', hS₁'.trans hS₂'.isIsotopicRelBoundary, hψ', rfl⟩, Functor.map_comp]

end IsFormalValue

end Canon.LinkCobordism

end
