import Canon.KhovanovRozansky.CobordismMap
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Canon.Lemmas.Knot.Cobordism.Symm

/-!
# The maps of cobordisms form a functor

Movies that present two link cobordisms present, one after the other, the stack of the two.  So the
map of a stack is the composite of maps of the two movies, and the map of a product is the identity.

## Main results

* `Checks.KhovanovRozansky.exists_represents_comp`: the movie of a stack.
* `Checks.KhovanovRozansky.isMovieMap_comp_iff`: the maps of a movie in two parts.
* `Checks.KhovanovRozansky.exists_comp_of_isCobordismMap_stack`: the map of a stack.
* `Checks.KhovanovRozansky.eq_id_of_isCobordismMap_cylinder`: the map of a product.
* `Checks.KhovanovRozansky.isCobordismMap_stack`: the map of a stack, without Reidemeister moves.
-/

open CategoryTheory Knot KhovanovRozansky FurtherTheory

namespace Checks.KhovanovRozansky

variable {X Y Z : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y} {H : Frame Z}
  {J J' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Frame Z)} {m : Movie X Y} {n : ℕ}

/-- A movie presents with a cobordism every cobordism isotopic to it. -/
theorem represents_of_isotopicB {S S' : LinkCobordism F.link G.link} (h : m.Represents F J G S)
    (hS : S'.IsotopicB S) : m.Represents F J G S' :=
  let ⟨S'', h₁, h₂⟩ := h
  ⟨S'', isotopicB_compose hS h₁, h₂⟩

/-- A step after a movie presents the stack of what the two present. -/
theorem exists_represents_snoc {s : MovieStep Y Z} {S : LinkCobordism F.link G.link}
    {T : LinkCobordism G.link H.link} (h : m.Represents F J G S) (hT : s.IsShownBy G H T) :
    ∃ K, (m.snoc s).Represents F K H (S.stack T) := by
  cases m with
  | nil =>
    obtain ⟨-, rfl, hS⟩ := (Movie.represents_nil F G J S).1 h
    exact ⟨[], represents_of_isotopicB ((Movie.represents_single s F [] H T).2 ⟨rfl, hT⟩)
      (isotopicB_compose (hS.stack_left T) (LinkCobordism.isotopic_cylinder_stack T).symm)⟩
  | cons m' s' =>
    exact ⟨J ++ [⟨Y, G⟩], (Movie.represents_snoc_snoc m' s' s F _ H _).2
      ⟨J, G, S, T, rfl, h, hT, isotopicB_self _⟩⟩

/-- Two movies of which the first ends with the frame that begins the second present, one after the
other, the stack of the two cobordisms that they present. -/
theorem exists_represents_comp {S : LinkCobordism F.link G.link} (h : m.Represents F J G S) :
    ∀ {Z : Σ P : Diagram.PD, P.Orientation} (m' : Movie Y Z) {H : Frame Z}
      {J' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Frame Z)}
      {T : LinkCobordism G.link H.link}, m'.Represents G J' H T →
      ∃ K, Movie.Represents (@Quiver.Path.comp _ movieQuiver _ _ _ m m') F K H (S.stack T)
  | _, @Quiver.Path.nil _ movieQuiver _, H, J', T, h' => by
    obtain ⟨-, rfl, hT⟩ := (Movie.represents_nil G H J' T).1 h'
    exact ⟨J, represents_of_isotopicB h (isotopicB_compose (hT.stack_right S)
      (LinkCobordism.isotopic_stack_cylinder S).symm)⟩
  | _, @Quiver.Path.cons _ movieQuiver _ _ _ (@Quiver.Path.nil _ movieQuiver _) s, H, J', T, h' =>
    exists_represents_snoc h ((Movie.represents_single s G J' H T).1 h').2
  | _, @Quiver.Path.cons _ movieQuiver _ _ _ (@Quiver.Path.cons _ movieQuiver _ _ _ m₂ s₂) s,
      H, J', T, h' => by
    obtain ⟨J₁, G', T₁, E, -, h₁, hE, hT⟩ := (Movie.represents_snoc_snoc m₂ s₂ s G J' H T).1 h'
    obtain ⟨K, hK⟩ := exists_represents_comp h (@Quiver.Path.cons _ movieQuiver _ _ _ m₂ s₂) h₁
    exact ⟨K ++ [⟨_, G'⟩], (Movie.represents_snoc_snoc _ s₂ s F _ H _).2
      ⟨K, G', S.stack T₁, E, rfl, hK, hE, isotopicB_compose (hT.stack_right S)
        (LinkCobordism.isotopic_stack_assoc S T₁ E).symm⟩⟩

/-- The maps of a movie in two parts are the composites of maps of the parts, in their order. -/
theorem isMovieMap_comp_iff (m : Movie X Y) :
    ∀ {Z : Σ P : Diagram.PD, P.Orientation} (m' : Movie Y Z)
      (χ : homologyObject n X ⟶ homologyObject n Z),
      IsMovieMap n (@Quiver.Path.comp _ movieQuiver _ _ _ m m') χ ↔
        ∃ φ ψ, IsMovieMap n m φ ∧ IsMovieMap n m' ψ ∧ χ = φ ≫ ψ
  | _, @Quiver.Path.nil _ movieQuiver _, χ => by
    constructor
    · exact fun h => ⟨χ, 𝟙 _, h, rfl, (Category.comp_id χ).symm⟩
    · rintro ⟨φ, ψ, h, rfl, rfl⟩
      rwa [Category.comp_id]
  | _, @Quiver.Path.cons _ movieQuiver _ _ _ m' s, χ => by
    constructor
    · rintro ⟨ψ, ω, h, hs, rfl⟩
      obtain ⟨φ, ψ', h₁, h₂, rfl⟩ := (isMovieMap_comp_iff m m' ψ).1 h
      exact ⟨φ, ψ' ≫ ω, h₁, ⟨ψ', ω, h₂, hs, rfl⟩, Category.assoc _ _ _⟩
    · rintro ⟨φ, _, h₁, ⟨ψ', ω, h₂, hs, rfl⟩, rfl⟩
      exact ⟨φ ≫ ψ', ω, (isMovieMap_comp_iff m m' _).2 ⟨φ, ψ', h₁, h₂, rfl⟩, hs,
        (Category.assoc _ _ _).symm⟩

/-- **The map of a stack is a composite**: whatever movies present two cobordisms, the map of the
stack is a map of the first movie followed by a map of the second. -/
theorem exists_comp_of_isCobordismMap_stack {m' : Movie Y Z} {S : LinkCobordism F.link G.link}
    {T : LinkCobordism G.link H.link} (h : m.Represents F J G S) (h' : m'.Represents G J' H T)
    {χ : homologyObject n X ⟶ homologyObject n Z} (hχ : IsCobordismMap n F H (S.stack T) χ) :
    ∃ φ ψ, IsMovieMap n m φ ∧ IsMovieMap n m' ψ ∧ χ = φ ≫ ψ :=
  let ⟨K, hK⟩ := exists_represents_comp h m' h'
  (isMovieMap_comp_iff m m' χ).1 (hχ.2 _ K hK)

/-- **The map of a product cobordism is the identity**, and nothing else. -/
theorem eq_id_of_isCobordismMap_cylinder {χ : homologyObject n X ⟶ homologyObject n X}
    (hχ : IsCobordismMap n F F (LinkCobordism.cylinder F.link) χ) : χ = 𝟙 _ :=
  hχ.2 (Movie.nil X) [] ((Movie.represents_nil F F [] _).2 ⟨rfl, rfl, isotopicB_self _⟩)

/-- A step that is no Reidemeister move has one map at most. -/
theorem isStepMap_unique {s : MovieStep X Y} (hs : s.kind ≠ .reidemeister)
    {φ ψ : homologyObject n X ⟶ homologyObject n Y} (hφ : IsStepMap n s φ)
    (hψ : IsStepMap n s ψ) : φ = ψ := by
  obtain ⟨-, L, hL, ⟨g, f, hg, rfl, -, hf⟩, -⟩ := hφ
  obtain ⟨-, L', -, -, huniq⟩ := hψ
  exact (huniq L hL (fun h => absurd h hs) g f hg hf).symm

/-- No step of the movie is a Reidemeister move. -/
def IsWithoutReidemeister (m : Movie X Y) : Prop :=
  ∀ (A B : Σ P : Diagram.PD, P.Orientation) (m₁ : Movie X A) (s : MovieStep A B) (m₂ : Movie B Y),
    m = @Quiver.Path.comp _ movieQuiver _ _ _ (m₁.snoc s) m₂ → s.kind ≠ .reidemeister

/-- A movie without Reidemeister moves has one map at most. -/
theorem isMovieMap_unique : ∀ {Y : Σ P : Diagram.PD, P.Orientation} {m : Movie X Y},
    IsWithoutReidemeister m → ∀ {φ φ' : homologyObject n X ⟶ homologyObject n Y},
      IsMovieMap n m φ → IsMovieMap n m φ' → φ = φ'
  | _, @Quiver.Path.nil _ movieQuiver _, _, _, _, h, h' => h.trans h'.symm
  | _, @Quiver.Path.cons _ movieQuiver _ _ _ m s, hm, _, _, h, h' => by
    obtain ⟨ψ, ω, h₁, h₂, rfl⟩ := h
    obtain ⟨ψ', ω', h₁', h₂', rfl⟩ := h'
    rw [isMovieMap_unique (m := m) (fun A B m₁ t m₂ e => hm A B m₁ t (m₂.snoc s) (by rw [e]; rfl))
      h₁ h₁', isStepMap_unique (hm _ _ m s (Movie.nil _) rfl) h₂ h₂']

/-- **The maps of cobordisms form a functor**: for two cobordisms that movies without Reidemeister
moves present, the map of the stack is the map of the first followed by that of the second. -/
theorem isCobordismMap_stack {m' : Movie Y Z} {S : LinkCobordism F.link G.link}
    {T : LinkCobordism G.link H.link} (h : m.Represents F J G S) (h' : m'.Represents G J' H T)
    (hm : IsWithoutReidemeister m) (hm' : IsWithoutReidemeister m')
    {φ : homologyObject n X ⟶ homologyObject n Y} {ψ : homologyObject n Y ⟶ homologyObject n Z}
    {χ : homologyObject n X ⟶ homologyObject n Z} (hφ : IsCobordismMap n F G S φ)
    (hψ : IsCobordismMap n G H T ψ) (hχ : IsCobordismMap n F H (S.stack T) χ) : χ = φ ≫ ψ := by
  obtain ⟨φ', ψ', h₁, h₂, rfl⟩ := exists_comp_of_isCobordismMap_stack h h' hχ
  rw [isMovieMap_unique hm (hφ.2 m J h) h₁, isMovieMap_unique hm' (hψ.2 m' J' h') h₂]

end Checks.KhovanovRozansky
