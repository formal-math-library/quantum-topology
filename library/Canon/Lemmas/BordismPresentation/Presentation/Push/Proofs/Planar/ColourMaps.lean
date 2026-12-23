/-
An injective map of colours keeps the twists of segments of coloured letters.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Segments

/-!
# Maps of colours at letters

A map of colours carries the automorphisms of an open forest to those of the forest in the new
colours.  When it keeps letters behind, loops, merges and exchanges and is injective, it keeps the
twists of segments.

## Main definitions

* `Push.mappedHom`: automorphisms carried by a map of colours.
* `Push.HasMapLaws`: the laws used.

## Main results

* `Push.HasMapLaws.mem`.
-/

universe o w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

open MappingClass

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  (m : tensorObj a a ⟶ a) (i : unit ⟶ a) {q r : ℕ}

/-- Automorphisms of an open forest carried by a map of colours. -/
def mappedHom (F : Forest.ColourMap m q r)
    (h : Forest.addAll i q ≫ F.hom ≅ Forest.addAll i r) {L : List PUnit.{o + 1}}
    (cs : NestColouring q L) :
    Aut (Forest.openForest m i q cs) →* Aut (Forest.openForest m i r (cs.map F.toFun)) :=
  (carryHom (Forest.mapCell F h cs)).comp (afterHom (Forest.openForest m i q cs) F.hom)

variable
  (μ : (c : Fin q) → Forest.Carries (Forest.pantsHead m (Forest.slots a q)) (Forest.act m q c)
    (Forest.act m q c))
  (σ : (c d : Fin q) → Forest.Carries (Forest.shift (Forest.act m q c)) (Forest.act m q c)
    (Forest.act m q d))
  (μ' : (c : Fin r) → Forest.Carries (Forest.pantsHead m (Forest.slots a r)) (Forest.act m r c)
    (Forest.act m r c))
  (σ' : (c d : Fin r) → Forest.Carries (Forest.shift (Forest.act m r c)) (Forest.act m r c)
    (Forest.act m r d))
  (θ : Aut (𝟙 a))

/-- The laws of a map of colours which keep the twists of segments. -/
structure HasMapLaws (F : Forest.ColourMap m q r)
    (h : Forest.addAll i q ≫ F.hom ≅ Forest.addAll i r) : Prop where
  /-- It keeps what is behind a letter. -/
  map_behind {L : List PUnit.{o + 1}} (c : Fin q) (cs : NestColouring q L)
    (x : Aut (Forest.openForest m i q cs)) :
    mappedHom m i F h (L := PUnit.unit :: L) (c, cs)
        (behindLetter (Forest.act m q c) (Forest.openForest m i q cs) x) =
      behindLetter (Forest.act m r (F.toFun c)) _ (mappedHom m i F h cs x)
  /-- It keeps the loop of a letter. -/
  map_letterLoop {L : List PUnit.{o + 1}} (c : Fin q) (cs : NestColouring q L) :
    mappedHom m i F h (L := PUnit.unit :: L) (c, cs)
        (letterLoop (Forest.act m q c) (Forest.openForest m i q cs) θ) =
      letterLoop (Forest.act m r (F.toFun c)) (Forest.openForest m i r (cs.map F.toFun)) θ
  /-- It commutes with merges. -/
  map_merge {L : List PUnit.{o + 1}} (c : Fin q) (cs : NestColouring q L)
    (x : Aut (Forest.openForest m i q (L := PUnit.unit :: L) (c, cs))) :
    mappedHom m i F h (L := PUnit.unit :: PUnit.unit :: L) (c, c, cs)
        ((Move.merge (Forest.openForest m i q cs) (μ c)).pull x) =
      (Move.merge (Forest.openForest m i r (cs.map F.toFun)) (μ' (F.toFun c))).pull
        (mappedHom m i F h (L := PUnit.unit :: L) (c, cs) x)
  /-- It commutes with exchanges of colours which stay apart. -/
  map_exchange {L : List PUnit.{o + 1}} {c d : Fin q} (hcd : F.toFun c ≠ F.toFun d)
    (cs : NestColouring q L)
    (x : Aut (Forest.openForest m i q (L := PUnit.unit :: PUnit.unit :: L) (d, c, cs))) :
    mappedHom m i F h (L := PUnit.unit :: PUnit.unit :: L) (c, d, cs)
        ((Move.exchange (Forest.openForest m i q cs) (σ c d)).pull x) =
      (Move.exchange (Forest.openForest m i r (cs.map F.toFun))
          (σ' (F.toFun c) (F.toFun d))).pull
        (mappedHom m i F h (L := PUnit.unit :: PUnit.unit :: L) (d, c, cs) x)

variable {m i μ σ μ' σ' θ} {F : Forest.ColourMap m q r}
  {h : Forest.addAll i q ≫ F.hom ≅ Forest.addAll i r}

/-- The twist of an initial segment is carried to the twist of one. -/
theorem HasMapLaws.map_headSegment (hm : HasMapLaws.{o} m i μ σ μ' σ' θ F h)
    (hinj : Function.Injective F.toFun) (c : Fin q) :
    ∀ (L : List PUnit.{o + 1}) (cs : NestColouring q L) (j : ℕ),
      mappedHom m i F h (L := PUnit.unit :: L) (c, cs) (headSegment m i c μ σ θ L cs j) =
        headSegment m i (F.toFun c) μ' σ' θ L (cs.map F.toFun) j
  | L, cs, 0 => by
    rw [headSegment, headSegment]
    exact hm.map_letterLoop c cs
  | [], _, j + 1 => by
    rw [headSegment, headSegment]
    exact map_one _
  | x :: L, (d, cs), j + 1 => by
    cases x
    by_cases hd : d = c
    · cases hd
      rw [headSegment_cons_self, hm.map_merge, hm.map_headSegment hinj c L cs j]
      exact (headSegment_cons_self (F.toFun c) _ L (cs.map F.toFun) j).symm
    · rw [headSegment_cons_ne hd, hm.map_exchange (fun e => hd (hinj e).symm)]
      erw [hm.map_behind (L := PUnit.unit :: L) d (c, cs),
        hm.map_headSegment hinj c L cs (j + 1)]
      exact (headSegment_cons_ne (fun e => hd (hinj e)) _ L (cs.map F.toFun) j).symm

/-- **An injective map of colours keeps the twists of segments.** -/
theorem HasMapLaws.mem (hm : HasMapLaws.{o} m i μ σ μ' σ' θ F h)
    (hinj : Function.Injective F.toFun) :
    ∀ {L : List PUnit.{o + 1}} {cs : NestColouring q L} {x : Aut (Forest.openForest m i q cs)},
      x ∈ segmentSubgroup m i μ σ θ L cs →
        mappedHom m i F h cs x ∈ segmentSubgroup m i μ' σ' θ L (cs.map F.toFun)
  | [], cs, x, hx => by
    rw [segmentSubgroup, Subgroup.mem_bot] at hx
    rw [hx, map_one]
    exact one_mem _
  | y :: L, (c, cs), x, hx => by
    cases y
    refine (show segmentSubgroup m i μ σ θ (PUnit.unit :: L) (c, cs) ≤
      (segmentSubgroup m i μ' σ' θ (PUnit.unit :: L) _).comap
        (mappedHom m i F h (L := PUnit.unit :: L) (c, cs)) from ?_) hx
    rw [segmentSubgroup]
    refine sup_le ?_ ((Subgroup.closure_le _).2 ?_)
    · rintro _ ⟨g, hg, rfl⟩
      rw [Subgroup.mem_comap, hm.map_behind]
      exact behindLetter_mem _ (hm.mem hinj hg)
    · rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap, hm.map_headSegment hinj c L cs j]
      exact headSegment_mem _ L _ j

end BordismPresentation.Push
