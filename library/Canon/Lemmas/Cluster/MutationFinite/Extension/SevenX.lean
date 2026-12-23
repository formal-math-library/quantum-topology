import Canon.Lemmas.Cluster.MutationFinite.ExtensionCheck

/-!
# The extensions of the representative of type `X₇` by one vertex

A certificate that every nonzero extension of the representative with entries at most two in
absolute value has an unbounded class.
-/

namespace Cluster.Quiv

/-- A part of the certificate: the rows that begin with `[-2]`. -/
def extTreeSevenXPart1 : ExtTree :=
  (.branch
    (.big [0, 1, 7] [1] 2 0)
    (.big [0, 1, 7] [1] 2 0)
    (.big [0, 1, 7] [1, 0, 2] 1 0)
    (.big [0, 1, 7] [2] 1 0)
    (.big [0, 1, 7] [2] 1 0))

/-- The part for the rows that begin with `[-2]` is correct. -/
theorem check_extTreeSevenXPart1 :
    extTreeSevenXPart1.check (repRows .X₇) (ExceptionalType.rank .X₇)
      [] [-2] = true := by
  decide +kernel

/-- A part of the certificate: the rows that begin with `[-1]`. -/
def extTreeSevenXPart2 : ExtTree :=
  (.branch
    (.big [0, 1, 7] [1] 2 0)
    (.branch
      (.big [0, 2, 7] [0] 2 1)
      (.big [1, 2, 7] [1] 2 0)
      (.big [0, 1, 2, 7] [1, 2, 3] 1 0)
      (.big [1, 2, 7] [2] 1 0)
      (.big [1, 2, 7] [2] 1 0))
    (.branch
      (.big [0, 2, 7] [0] 2 1)
      (.big [0, 1, 2, 7] [2, 0] 3 1)
      (.branch
        (.big [0, 3, 7] [1] 2 0)
        (.big [0, 2, 3, 7] [2, 0, 3] 1 0)
        (.branch
          (.big [0, 4, 7] [0] 2 1)
          (.big [0, 3, 4, 7] [2, 0] 3 1)
          (.branch
            (.big [0, 5, 7] [1] 2 0)
            (.big [0, 4, 5, 7] [2, 0, 3] 1 0)
            (.big [0, 1, 2, 4, 5, 7] [0, 1, 2, 4, 3] 5 4)
            (.big [0, 4, 5, 7] [3, 0, 2] 1 0)
            (.big [0, 5, 7] [2] 1 0))
          (.big [3, 4, 7] [0, 1, 0] 2 1)
          (.big [3, 4, 7] [0, 1] 2 0))
        (.big [0, 2, 3, 7] [3, 0, 2] 1 0)
        (.big [0, 3, 7] [2] 1 0))
      (.big [1, 2, 7] [0, 1, 0] 2 1)
      (.big [1, 2, 7] [0, 1] 2 0))
    (.branch
      (.big [0, 2, 7] [0] 2 1)
      (.branch
        (.big [0, 3, 7] [1] 2 0)
        (.big [0, 2, 3, 7] [0, 2] 3 1)
        (.big [0, 2, 3, 7] [0, 2, 1, 3] 2 1)
        (.big [0, 2, 3, 7] [0, 3] 2 1)
        (.big [0, 3, 7] [2] 1 0))
      (.big [1, 2, 7] [0, 1] 2 0)
      (.big [1, 2, 7] [0] 2 1)
      (.big [1, 2, 7] [0] 2 1))
    (.big [0, 1, 7] [2] 1 0))

/-- The part for the rows that begin with `[-1]` is correct. -/
theorem check_extTreeSevenXPart2 :
    extTreeSevenXPart2.check (repRows .X₇) (ExceptionalType.rank .X₇)
      [] [-1] = true := by
  decide +kernel

/-- A part of the certificate: the rows that begin with `[0]`. -/
def extTreeSevenXPart3 : ExtTree :=
  (.branch
    (.big [0, 1, 7] [1, 2] 1 0)
    (.branch
      (.big [1, 2, 7] [1] 2 0)
      (.big [1, 2, 7] [1] 2 0)
      (.big [1, 2, 7] [1, 0, 1] 2 0)
      (.big [1, 2, 7] [2] 1 0)
      (.big [1, 2, 7] [2] 1 0))
    (.branch
      (.big [1, 2, 7] [1] 2 0)
      (.big [1, 2, 7] [1, 0] 2 1)
      (.branch
        (.big [0, 3, 7] [1, 2] 1 0)
        (.branch
          (.big [3, 4, 7] [1] 2 0)
          (.big [3, 4, 7] [1] 2 0)
          (.big [3, 4, 7] [1, 0, 1] 2 0)
          (.big [3, 4, 7] [2] 1 0)
          (.big [3, 4, 7] [2] 1 0))
        (.branch
          (.big [3, 4, 7] [1] 2 0)
          (.big [3, 4, 7] [1, 0] 2 1)
          (.branch
            (.big [0, 5, 7] [1, 2] 1 0)
            (.big [0, 1, 2, 4, 5, 7] [0, 1, 2, 4, 3] 5 4)
            (.branch
              (.big [5, 6, 7] [1] 2 0)
              (.big [5, 6, 7] [1, 0] 2 1)
              .zero
              (.big [5, 6, 7] [0, 1, 0] 2 1)
              (.big [5, 6, 7] [0, 1] 2 0))
            (.branch
              (.big [5, 6, 7] [1] 2 0)
              (.big [0, 1, 2, 3, 6, 7] [0, 1, 2, 3, 4, 3] 5 4)
              (.big [5, 6, 7] [0, 1] 2 0)
              (.big [5, 6, 7] [0] 2 1)
              (.big [5, 6, 7] [0] 2 1))
            (.big [0, 5, 7] [0, 1, 2] 1 0))
          (.big [3, 4, 7] [0, 1, 0] 2 1)
          (.big [3, 4, 7] [0, 1] 2 0))
        (.branch
          (.big [3, 4, 7] [1] 2 0)
          (.branch
            (.big [0, 4, 5, 7] [0, 2] 3 1)
            (.big [0, 1, 2, 4, 5, 7] [0, 1, 2, 4] 5 3)
            (.branch
              (.big [5, 6, 7] [1] 2 0)
              (.big [5, 6, 7] [1, 0] 2 1)
              (.big [0, 1, 2, 4, 5, 7] [0, 1, 2, 4, 3, 4] 5 3)
              (.big [5, 6, 7] [0, 1, 0] 2 1)
              (.big [0, 3, 6, 7] [0, 2] 3 1))
            (.big [0, 1, 2, 4, 5, 7] [0, 1, 2, 5] 4 3)
            (.big [0, 4, 5, 7] [0, 3] 2 1))
          (.big [3, 4, 7] [0, 1] 2 0)
          (.big [3, 4, 7] [0] 2 1)
          (.big [3, 4, 7] [0] 2 1))
        (.big [0, 3, 7] [0, 1, 2] 1 0))
      (.big [1, 2, 7] [0, 1, 0] 2 1)
      (.big [1, 2, 7] [0, 1] 2 0))
    (.branch
      (.big [1, 2, 7] [1] 2 0)
      (.branch
        (.big [0, 2, 3, 7] [0, 2] 3 1)
        (.branch
          (.big [3, 4, 7] [1] 2 0)
          (.big [3, 4, 7] [1] 2 0)
          (.big [3, 4, 7] [1, 0, 1] 2 0)
          (.big [3, 4, 7] [2] 1 0)
          (.big [3, 4, 7] [2] 1 0))
        (.branch
          (.big [3, 4, 7] [1] 2 0)
          (.big [3, 4, 7] [1, 0] 2 1)
          (.branch
            (.big [0, 2, 5, 7] [0, 2] 3 1)
            (.big [0, 2, 3, 4, 5, 7] [0, 2, 3, 4] 5 1)
            (.branch
              (.big [5, 6, 7] [1] 2 0)
              (.big [5, 6, 7] [1, 0] 2 1)
              (.big [0, 1, 2, 3, 4, 5, 6, 7] [0, 7, 5, 2, 4, 6, 3] 5 1)
              (.big [5, 6, 7] [0, 1, 0] 2 1)
              (.big [0, 1, 6, 7] [0, 2] 3 1))
            (.big [0, 2, 3, 4, 5, 7] [0, 2, 3, 5] 4 1)
            (.big [0, 2, 5, 7] [0, 3] 2 1))
          (.big [3, 4, 7] [0, 1, 0] 2 1)
          (.big [0, 1, 4, 7] [0, 2] 3 1))
        (.branch
          (.big [3, 4, 7] [1] 2 0)
          (.branch
            (.big [0, 4, 5, 7] [0, 2] 3 1)
            (.big [0, 1, 4, 5, 7] [0, 3, 4] 2 1)
            (.big [0, 1, 4, 5, 7] [0, 3, 4, 1, 2] 1 0)
            (.big [0, 1, 2, 4, 5, 7] [0, 1, 2, 5] 4 3)
            (.big [0, 4, 5, 7] [0, 3] 2 1))
          (.big [3, 4, 7] [0, 1] 2 0)
          (.big [3, 4, 7] [0] 2 1)
          (.big [3, 4, 7] [0] 2 1))
        (.big [0, 2, 3, 7] [0, 3] 2 1))
      (.big [1, 2, 7] [0, 1] 2 0)
      (.big [1, 2, 7] [0] 2 1)
      (.big [1, 2, 7] [0] 2 1))
    (.big [0, 1, 7] [0, 1, 2] 1 0))

/-- The part for the rows that begin with `[0]` is correct. -/
theorem check_extTreeSevenXPart3 :
    extTreeSevenXPart3.check (repRows .X₇) (ExceptionalType.rank .X₇)
      [] [0] = true := by
  decide +kernel

/-- A part of the certificate: the rows that begin with `[1]`. -/
def extTreeSevenXPart4 : ExtTree :=
  (.branch
    (.branch
      (.big [1, 2, 7] [1] 2 0)
      (.big [1, 2, 7] [1] 2 0)
      (.big [1, 2, 7] [1, 0] 2 1)
      (.big [1, 2, 7] [2] 1 0)
      (.big [0, 2, 7] [1] 2 0))
    (.branch
      (.big [1, 2, 7] [1] 2 0)
      (.big [1, 2, 7] [1] 2 0)
      (.big [1, 2, 7] [1, 0, 1] 2 0)
      (.big [1, 2, 7] [2] 1 0)
      (.big [0, 2, 7] [1] 2 0))
    (.branch
      (.big [1, 2, 7] [1] 2 0)
      (.big [1, 2, 7] [1, 0] 2 1)
      (.branch
        (.branch
          (.big [3, 4, 7] [1] 2 0)
          (.big [3, 4, 7] [1] 2 0)
          (.big [3, 4, 7] [1, 0] 2 1)
          (.big [3, 4, 7] [2] 1 0)
          (.big [0, 4, 7] [1] 2 0))
        (.branch
          (.big [3, 4, 7] [1] 2 0)
          (.big [3, 4, 7] [1] 2 0)
          (.big [3, 4, 7] [1, 0, 1] 2 0)
          (.big [3, 4, 7] [2] 1 0)
          (.big [0, 4, 7] [1] 2 0))
        (.branch
          (.big [3, 4, 7] [1] 2 0)
          (.big [3, 4, 7] [1, 0] 2 1)
          (.branch
            (.branch
              (.big [5, 6, 7] [1] 2 0)
              (.big [5, 6, 7] [1] 2 0)
              (.big [5, 6, 7] [1, 0] 2 1)
              (.big [5, 6, 7] [2] 1 0)
              (.big [0, 6, 7] [1] 2 0))
            (.branch
              (.big [5, 6, 7] [1] 2 0)
              (.big [5, 6, 7] [1] 2 0)
              (.big [5, 6, 7] [1, 0, 1] 2 0)
              (.big [5, 6, 7] [2] 1 0)
              (.big [0, 6, 7] [1] 2 0))
            (.big [0, 1, 2, 3, 5, 7] [0, 1, 2, 3, 4] 5 2)
            (.big [0, 1, 2, 5, 7] [0, 1, 2] 4 3)
            (.big [0, 5, 7] [0] 2 1))
          (.big [0, 1, 3, 4, 7] [0, 2, 3] 4 1)
          (.big [0, 4, 7] [1] 2 0))
        (.big [0, 1, 2, 3, 7] [0, 1, 2] 4 3)
        (.big [0, 3, 7] [0] 2 1))
      (.big [0, 1, 2, 7] [1, 2, 0] 3 1)
      (.big [0, 2, 7] [1] 2 0))
    (.branch
      (.big [1, 2, 7] [1] 2 0)
      (.branch
        (.big [0, 1, 3, 7] [3, 0] 2 1)
        (.branch
          (.big [3, 4, 7] [1] 2 0)
          (.big [3, 4, 7] [1] 2 0)
          (.big [0, 1, 3, 4, 7] [3, 0, 4] 2 1)
          (.big [3, 4, 7] [2] 1 0)
          (.big [0, 4, 7] [1] 2 0))
        (.big [0, 2, 3, 7] [3, 0, 1] 2 0)
        (.big [0, 2, 3, 7] [0, 3] 2 1)
        (.big [0, 3, 7] [0] 2 1))
      (.big [0, 1, 2, 7] [1, 0] 3 2)
      (.big [1, 2, 7] [0] 2 1)
      (.big [1, 2, 7] [0] 2 1))
    (.big [0, 1, 7] [0] 2 1))

/-- The part for the rows that begin with `[1]` is correct. -/
theorem check_extTreeSevenXPart4 :
    extTreeSevenXPart4.check (repRows .X₇) (ExceptionalType.rank .X₇)
      [] [1] = true := by
  decide +kernel

/-- A part of the certificate: the rows that begin with `[2]`. -/
def extTreeSevenXPart5 : ExtTree :=
  (.branch
    (.big [0, 1, 7] [2] 1 0)
    (.branch
      (.big [1, 2, 7] [1] 2 0)
      (.big [1, 2, 7] [1] 2 0)
      (.big [0, 1, 2, 7] [2, 3] 1 0)
      (.big [0, 2, 7] [1] 2 0)
      (.big [0, 2, 7] [1] 2 0))
    (.big [0, 1, 7] [0, 2] 1 0)
    (.big [0, 1, 7] [0] 2 1)
    (.big [0, 1, 7] [0] 2 1))

/-- The part for the rows that begin with `[2]` is correct. -/
theorem check_extTreeSevenXPart5 :
    extTreeSevenXPart5.check (repRows .X₇) (ExceptionalType.rank .X₇)
      [] [2] = true := by
  decide +kernel

/-- The certificate for the one-vertex extensions of the representative of type `X₇`. -/
def extTreeSevenX : ExtTree :=
  .branch extTreeSevenXPart1 extTreeSevenXPart2 extTreeSevenXPart3 extTreeSevenXPart4 extTreeSevenXPart5

/-- The certificate for the one-vertex extensions of type `X₇` is correct. -/
theorem check_extTreeSevenX :
    extTreeSevenX.check (repRows .X₇) (ExceptionalType.rank .X₇)
      [] [] = true :=
  ExtTree.check_branch (by decide)
    check_extTreeSevenXPart1
    check_extTreeSevenXPart2
    check_extTreeSevenXPart3
    check_extTreeSevenXPart4
    check_extTreeSevenXPart5

end Cluster.Quiv
