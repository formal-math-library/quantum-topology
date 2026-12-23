/-
Covering morphisms of families of two and of three marked surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSingles
import Canon.Lemmas.FactorizationHomology.PlaneProduct
import Canon.Lemmas.InfinityCat.OperadicNervePair

/-!
# Pairs and triples of marked surfaces

The covering morphisms from a pair or a triple of marked surfaces to one surface, from a pair to a
pair member by member, and from a triple to a pair joining two members, with their composites.

* `FactorizationHomology.Bridge.pairTo`, `tripleTo`: to one surface.
* `FactorizationHomology.Bridge.pairMap`, `joinFirst`, `joinLast`: to a pair.
* `pairMap_pairTo`, `joinFirst_pairTo`, `joinLast_pairTo`: the composites.
-/

universe u

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface

variable {A B C A' B' D : MarkedPointSurface.{u}}

/-- The family of two marked surfaces. -/
abbrev markedPair (A B : MarkedPointSurface.{u}) : coveringClass.{u}.Wide :=
  ⟨Fam.pair _ _ A B⟩

/-- The family of three marked surfaces. -/
abbrev markedTriple (A B C : MarkedPointSurface.{u}) : coveringClass.{u}.Wide :=
  ⟨Fam.triple _ _ A B C⟩

/-- The family of one marked surface. -/
abbrev markedOne (A : MarkedPointSurface.{u}) : coveringClass.{u}.Wide :=
  ⟨Fam.singleObj _ _ A⟩

theorem fin_three_lt {i i' : Fin 3} (h : i < i') :
    (i = 0 ∧ i' = 1) ∨ (i = 0 ∧ i' = 2) ∨ (i = 1 ∧ i' = 2) := by
  revert h i i'
  decide

/-- The components of a morphism from three surfaces to one. -/
def tripleComponent (f : A ⟶ D) (g : B ⟶ D) (h : C ⟶ D) :
    ∀ i : Fin 3, (markedTriple A B C).fam.2 i ⟶ D
  | 0 => f
  | 1 => g
  | 2 => h

/-- The morphism from two surfaces to one. -/
def pairTo (f : A ⟶ D) (g : B ⟶ D)
    (hd : Disjoint (range (MarkedPointSurface.forget.map f))
      (range (MarkedPointSurface.forget.map g)))
    (hc : ∀ q ∈ D.marks, q ∈ range (MarkedPointSurface.forget.map f) ∨
      q ∈ range (MarkedPointSurface.forget.map g)) :
    markedPair A B ⟶ markedOne D :=
  ⟨Fam.Hom.ofPair f g (injective_markedForget_map f) (injective_markedForget_map g) hd,
    fun j q hq => by
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rcases hc q hq with h | h
      exacts [⟨(0 : Fin 2), f, rfl, h⟩, ⟨(1 : Fin 2), g, rfl, h⟩]⟩

theorem pairTo_congr {f f' : A ⟶ D} {g g' : B ⟶ D} (hf : f = f') (hg : g = g') (hd hc hd' hc') :
    pairTo f g hd hc = pairTo f' g' hd' hc' := by
  subst hf hg
  rfl

/-- The morphism from three surfaces to one. -/
def tripleTo (f : A ⟶ D) (g : B ⟶ D) (h : C ⟶ D)
    (hfg : Disjoint (range (MarkedPointSurface.forget.map f))
      (range (MarkedPointSurface.forget.map g)))
    (hfh : Disjoint (range (MarkedPointSurface.forget.map f))
      (range (MarkedPointSurface.forget.map h)))
    (hgh : Disjoint (range (MarkedPointSurface.forget.map g))
      (range (MarkedPointSurface.forget.map h)))
    (hc : ∀ q ∈ D.marks, q ∈ range (MarkedPointSurface.forget.map f) ∨
      q ∈ range (MarkedPointSurface.forget.map g) ∨
        q ∈ range (MarkedPointSurface.forget.map h)) :
    markedTriple A B C ⟶ markedOne D :=
  ⟨Fam.Hom.ofIndexed (X := (markedTriple A B C).fam) (Y := (markedOne D).fam)
      (fun _ => (0 : Fin 1)) (tripleComponent f g h) (fun _ => injective_markedForget_map _)
      fun i i' hii' x x' => Fam.sigma_mk_ne <| by
        rcases fin_three_lt hii' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hfg.ne_of_mem ⟨x, rfl⟩ ⟨x', rfl⟩, hfh.ne_of_mem ⟨x, rfl⟩ ⟨x', rfl⟩,
          hgh.ne_of_mem ⟨x, rfl⟩ ⟨x', rfl⟩],
    fun j q hq => by
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rcases hc q hq with h' | h' | h'
      exacts [⟨(0 : Fin 3), f, rfl, h'⟩, ⟨(1 : Fin 3), g, rfl, h'⟩, ⟨(2 : Fin 3), h, rfl, h'⟩]⟩

theorem tripleTo_congr {f f' : A ⟶ D} {g g' : B ⟶ D} {h h' : C ⟶ D} (hf : f = f') (hg : g = g')
    (hh : h = h') (hfg hfh hgh hc hfg' hfh' hgh' hc') :
    tripleTo f g h hfg hfh hgh hc = tripleTo f' g' h' hfg' hfh' hgh' hc' := by
  subst hf hg hh
  rfl

/-- The components of a morphism of pairs member by member. -/
def pairMapComponent (f : A ⟶ A') (g : B ⟶ B') :
    ∀ i : Fin 2, (markedPair A B).fam.2 i ⟶ (markedPair A' B').fam.2 i
  | 0 => f
  | 1 => g

/-- The morphism of pairs member by member. -/
def pairMap (f : A ⟶ A') (g : B ⟶ B')
    (hf : ∀ q ∈ A'.marks, q ∈ range (MarkedPointSurface.forget.map f))
    (hg : ∀ q ∈ B'.marks, q ∈ range (MarkedPointSurface.forget.map g)) :
    markedPair A B ⟶ markedPair A' B' :=
  ⟨Fam.Hom.ofIndexed (X := (markedPair A B).fam) (Y := (markedPair A' B').fam) id
      (pairMapComponent f g) (fun _ => injective_markedForget_map _)
      fun _ _ hii' _ _ => Fam.sigma_mk_ne_of_fst hii'.ne _ _,
    fun j q hq => by
      fin_cases j
      exacts [⟨(0 : Fin 2), f, rfl, hf q hq⟩, ⟨(1 : Fin 2), g, rfl, hg q hq⟩]⟩

/-- The components of the morphism that joins the first two of three members. -/
def joinFirstComponent (f : A ⟶ A') (g : B ⟶ A') (h : C ⟶ B') :
    ∀ i : Fin 3, (markedTriple A B C).fam.2 i ⟶
      (markedPair A' B').fam.2 ((![0, 0, 1] : Fin 3 → Fin 2) i)
  | 0 => f
  | 1 => g
  | 2 => h

/-- The morphism that joins the first two of three members. -/
def joinFirst (f : A ⟶ A') (g : B ⟶ A') (h : C ⟶ B')
    (hd : Disjoint (range (MarkedPointSurface.forget.map f))
      (range (MarkedPointSurface.forget.map g)))
    (hfg : ∀ q ∈ A'.marks, q ∈ range (MarkedPointSurface.forget.map f) ∨
      q ∈ range (MarkedPointSurface.forget.map g))
    (hh : ∀ q ∈ B'.marks, q ∈ range (MarkedPointSurface.forget.map h)) :
    markedTriple A B C ⟶ markedPair A' B' :=
  ⟨Fam.Hom.ofIndexed (X := (markedTriple A B C).fam) (Y := (markedPair A' B').fam)
      ![0, 0, 1] (joinFirstComponent f g h) (fun _ => injective_markedForget_map _)
      fun i i' hii' x x' => by
        rcases fin_three_lt hii' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [Fam.sigma_mk_ne (hd.ne_of_mem ⟨x, rfl⟩ ⟨x', rfl⟩),
          Fam.sigma_mk_ne_of_fst (show (0 : Fin 2) ≠ 1 by decide) _ _,
          Fam.sigma_mk_ne_of_fst (show (0 : Fin 2) ≠ 1 by decide) _ _],
    fun j q hq => by
      fin_cases j
      · rcases hfg q hq with h' | h'
        exacts [⟨(0 : Fin 3), f, rfl, h'⟩, ⟨(1 : Fin 3), g, rfl, h'⟩]
      · exact ⟨(2 : Fin 3), h, rfl, hh q hq⟩⟩

/-- The components of the morphism that joins the last two of three members. -/
def joinLastComponent (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ B') :
    ∀ i : Fin 3, (markedTriple A B C).fam.2 i ⟶
      (markedPair A' B').fam.2 ((![0, 1, 1] : Fin 3 → Fin 2) i)
  | 0 => f
  | 1 => g
  | 2 => h

/-- The morphism that joins the last two of three members. -/
def joinLast (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ B')
    (hd : Disjoint (range (MarkedPointSurface.forget.map g))
      (range (MarkedPointSurface.forget.map h)))
    (hf : ∀ q ∈ A'.marks, q ∈ range (MarkedPointSurface.forget.map f))
    (hgh : ∀ q ∈ B'.marks, q ∈ range (MarkedPointSurface.forget.map g) ∨
      q ∈ range (MarkedPointSurface.forget.map h)) :
    markedTriple A B C ⟶ markedPair A' B' :=
  ⟨Fam.Hom.ofIndexed (X := (markedTriple A B C).fam) (Y := (markedPair A' B').fam)
      ![0, 1, 1] (joinLastComponent f g h) (fun _ => injective_markedForget_map _)
      fun i i' hii' x x' => by
        rcases fin_three_lt hii' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [Fam.sigma_mk_ne_of_fst (show (0 : Fin 2) ≠ 1 by decide) _ _,
          Fam.sigma_mk_ne_of_fst (show (0 : Fin 2) ≠ 1 by decide) _ _,
          Fam.sigma_mk_ne (hd.ne_of_mem ⟨x, rfl⟩ ⟨x', rfl⟩)],
    fun j q hq => by
      fin_cases j
      · exact ⟨(0 : Fin 3), f, rfl, hf q hq⟩
      · rcases hgh q hq with h' | h'
        exacts [⟨(1 : Fin 3), g, rfl, h'⟩, ⟨(2 : Fin 3), h, rfl, h'⟩]⟩

/-- The identity hits the marks. -/
theorem hits_id (A : MarkedPointSurface.{u}) :
    ∀ q ∈ A.marks, q ∈ range (MarkedPointSurface.forget.map (𝟙 A)) :=
  fun q _ => ⟨q, MarkedPointSurface.forget.map_id_apply A q⟩

/-- Any embedding in a surface without marks hits the marks. -/
theorem hits_unmarked {S : Surface.{u} false} (f : A ⟶ unmarked S) :
    ∀ q ∈ (unmarked S).marks, q ∈ range (MarkedPointSurface.forget.map f) :=
  fun _ hq => absurd hq (Finset.notMem_empty _)

/-- Composites with maps of disjoint images have disjoint images. -/
theorem disjoint_comp (f : A ⟶ A') (g : B ⟶ B') {f' : A' ⟶ D} {g' : B' ⟶ D}
    (hd : Disjoint (range (MarkedPointSurface.forget.map f'))
      (range (MarkedPointSurface.forget.map g'))) :
    Disjoint (range (MarkedPointSurface.forget.map (f ≫ f')))
      (range (MarkedPointSurface.forget.map (g ≫ g'))) :=
  hd.mono
    (show range (MarkedPointSurface.forget.map (f ≫ f')) ⊆ range (MarkedPointSurface.forget.map f')
      from range_subset_iff.2 fun x => ⟨_, (MarkedPointSurface.forget.map_comp_apply f f' x).symm⟩)
    (show range (MarkedPointSurface.forget.map (g ≫ g')) ⊆ range (MarkedPointSurface.forget.map g')
      from range_subset_iff.2 fun x => ⟨_, (MarkedPointSurface.forget.map_comp_apply g g' x).symm⟩)

/-- Composites of maps that hit the marks with maps that together hit them do. -/
theorem hits_comp {f : A ⟶ A'} {g : B ⟶ B'} {f' : A' ⟶ D} {g' : B' ⟶ D}
    (hf : ∀ q ∈ A'.marks, q ∈ range (MarkedPointSurface.forget.map f))
    (hg : ∀ q ∈ B'.marks, q ∈ range (MarkedPointSurface.forget.map g))
    (hc : ∀ q ∈ D.marks, q ∈ range (MarkedPointSurface.forget.map f') ∨
      q ∈ range (MarkedPointSurface.forget.map g')) (q : D.surface) (hq : q ∈ D.marks) :
    q ∈ range (MarkedPointSurface.forget.map (f ≫ f')) ∨
      q ∈ range (MarkedPointSurface.forget.map (g ≫ g')) := by
  rcases hc q hq with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · obtain ⟨x, rfl⟩ := hf y ((f'.2 y).1 hq)
    exact Or.inl ⟨x, MarkedPointSurface.forget.map_comp_apply f f' x⟩
  · obtain ⟨x, rfl⟩ := hg y ((g'.2 y).1 hq)
    exact Or.inr ⟨x, MarkedPointSurface.forget.map_comp_apply g g' x⟩

theorem pairMap_pairTo (f : A ⟶ A') (g : B ⟶ B') (hf hg) (f' : A' ⟶ D) (g' : B' ⟶ D)
    (hd hc hd' hc') :
    pairMap f g hf hg ≫ pairTo f' g' hd hc = pairTo (f ≫ f') (g ≫ g') hd' hc' :=
  FamClass.wide_ext (Subtype.ext (funext fun i => by fin_cases i <;> rfl))

theorem joinFirst_pairTo (f : A ⟶ A') (g : B ⟶ A') (h : C ⟶ B') (hfg hc₁ hc₂) (f' : A' ⟶ D)
    (h' : B' ⟶ D) (hd hc hfg' hfh' hgh' hc') :
    joinFirst f g h hfg hc₁ hc₂ ≫ pairTo f' h' hd hc =
      tripleTo (f ≫ f') (g ≫ f') (h ≫ h') hfg' hfh' hgh' hc' :=
  FamClass.wide_ext (Subtype.ext (funext fun i => by fin_cases i <;> rfl))

theorem joinLast_pairTo (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ B') (hgh hc₁ hc₂) (f' : A' ⟶ D)
    (h' : B' ⟶ D) (hd hc hfg' hfh' hgh' hc') :
    joinLast f g h hgh hc₁ hc₂ ≫ pairTo f' h' hd hc =
      tripleTo (f ≫ f') (g ≫ h') (h ≫ h') hfg' hfh' hgh' hc' :=
  FamClass.wide_ext (Subtype.ext (funext fun i => by fin_cases i <;> rfl))

variable {T : Type*} [TopologicalSpace T]

theorem continuous_pairTo (f : T → (A ⟶ D)) (g : T → (B ⟶ D)) (hf : Continuous f)
    (hg : Continuous g)
    (hd : ∀ t, Disjoint (range (MarkedPointSurface.forget.map (f t)))
      (range (MarkedPointSurface.forget.map (g t))))
    (hc : ∀ t, ∀ q ∈ D.marks, q ∈ range (MarkedPointSurface.forget.map (f t)) ∨
      q ∈ range (MarkedPointSurface.forget.map (g t))) :
    Continuous fun t => pairTo (f t) (g t) (hd t) (hc t) := by
  refine continuous_induced_rng.2 ?_
  refine Fam.Hom.continuous_ofIndexed (X := (markedPair A B).fam) (Y := (markedOne D).fam)
    (fun _ => (0 : Fin 1)) (fun t => Fam.pairComponent (f t) (g t))
    (fun _ _ => injective_markedForget_map _) (fun t i i' hii' x x' => ?_) fun i => ?_
  · obtain ⟨rfl, rfl⟩ := Disk2Op.fin_two_lt hii'
    exact Fam.sigma_mk_ne ((hd t).ne_of_mem ⟨x, rfl⟩ ⟨x', rfl⟩)
  · fin_cases i
    exacts [hf, hg]

theorem continuous_tripleTo (f : T → (A ⟶ D)) (g : T → (B ⟶ D)) (h : T → (C ⟶ D))
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hfg : ∀ t, Disjoint (range (MarkedPointSurface.forget.map (f t)))
      (range (MarkedPointSurface.forget.map (g t))))
    (hfh : ∀ t, Disjoint (range (MarkedPointSurface.forget.map (f t)))
      (range (MarkedPointSurface.forget.map (h t))))
    (hgh : ∀ t, Disjoint (range (MarkedPointSurface.forget.map (g t)))
      (range (MarkedPointSurface.forget.map (h t))))
    (hc : ∀ t, ∀ q ∈ D.marks, q ∈ range (MarkedPointSurface.forget.map (f t)) ∨
      q ∈ range (MarkedPointSurface.forget.map (g t)) ∨
        q ∈ range (MarkedPointSurface.forget.map (h t))) :
    Continuous fun t => tripleTo (f t) (g t) (h t) (hfg t) (hfh t) (hgh t) (hc t) := by
  refine continuous_induced_rng.2 ?_
  refine Fam.Hom.continuous_ofIndexed (X := (markedTriple A B C).fam) (Y := (markedOne D).fam)
    (fun _ => (0 : Fin 1)) (fun t => tripleComponent (f t) (g t) (h t))
    (fun _ _ => injective_markedForget_map _) (fun t i i' hii' x x' => Fam.sigma_mk_ne ?_)
    fun i => ?_
  · rcases fin_three_lt hii' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [(hfg t).ne_of_mem ⟨x, rfl⟩ ⟨x', rfl⟩, (hfh t).ne_of_mem ⟨x, rfl⟩ ⟨x', rfl⟩,
      (hgh t).ne_of_mem ⟨x, rfl⟩ ⟨x', rfl⟩]
  · fin_cases i
    exacts [hf, hg, hh]

end FactorizationHomology.Bridge

end
